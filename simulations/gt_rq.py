"""
GT-RQ (Game-Theoretic Resilience Quotient) Monte Carlo simulation.

Canonical operational form (the Chapter 2 bridge to the master equation
GT-RQ = μ_eff / (λ_eff + γ₀E), with γ₀ = 1 period⁻¹):

  GT-RQ = (D × R) / [(A × V × I)(1 + BC_target) + E_topo]

  μ_eff = D × R                    detection (0–1) × remediation speed (0–1)
  λ_eff = (A × V × I)(1 + BC_target)
          A = attack frequency (events/year), V = vulnerability (0–1),
          I = impact (0–1); BC_target = max BC for Stackelberg (adversarial)
          targeting, mean BC for random failure
  E_topo = clip(1 − H_norm(BC), E_MIN, E_MAX)
          topological concentration: 0.01 for a perfectly flat BC
          distribution, 0.99 for a single chokepoint. Higher = more fragile,
          the same orientation as Entropy.lean.

Targeting enters once, through (1 + BC_target). (Adversarial mode does not
multiply V and I by a boost drawn from the BC p75/mean ratio, because that would
count targeting three times and collapse to the floor on the most concentrated
graphs.)

E_topo is a share-concentration proxy, not a magnitude: it ignores how large
the BCs are and is sensitive to node count and pendant vertices (a complete
graph scores 0.01, the same graph plus one leaf 0.99). Compare it only across
connected graphs of comparable size, as the reference models are.

Risk is 1/GT-RQ (= GT-AA); VaR and CVaR are computed on it, with optional
percentile-bootstrap confidence intervals. Those CIs capture Monte Carlo
sampling error only, and because 1/GT-RQ is heavy-tailed (tail index ≈ 2,
from R ~ Beta(2,3) near 0) the CVaR interval under-covers (≈ 89% observed
for a nominal 95%).
"""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).parent))

import numpy as np
from dataclasses import dataclass
from typing import Optional, Sequence
from loader import load_snapshot
from bc import get_all_bc, compute_bc_networkx
from tail_risk import (
    BOOTSTRAP_SEED,
    DEFAULT_RESAMPLES,
    TailEstimate,
    cvar_at,
    ensemble_interval,
    paired_ratio_interval,
    tail_interval,
    var_at,
)

SEED = 42
N_ITER = 10_000
N_BOOT = 1_000

# Entropy bounds shared with lean4-proofs/GTSMDN/Basic.lean (E_MIN, E_MAX).
E_MIN = 0.01
E_MAX = 0.99

# The bootstrap draws from its own stream so enabling CIs never shifts the
# point estimates (which are pinned by reproducibility hashes).
_BOOT_SEED_OFFSET = 1_000_003


def shannon_dispersion(bc_values: Sequence[float]) -> float:
    """Shannon entropy H of the normalised BC distribution (nats).

    High H = paths spread evenly over many nodes (resilient). This is a
    *dispersion* measure; GT-RQ needs its complement, `topological_entropy`.
    """
    arr = np.asarray(bc_values, dtype=float)
    total = arr.sum()
    if total <= 0:
        return 0.0
    p = arr / total
    p = p[p > 0]
    return float(-np.sum(p * np.log(p)))


def topological_entropy(bc_values: Sequence[float]) -> float:
    """E_topo = clip(1 − H/ln n, E_MIN, E_MAX): BC concentration in [0.01, 0.99].

    Graphs with no shortest-path load (ΣBC = 0) or a single node have no
    concentration to measure and sit on the floor E_MIN.
    """
    n = len(bc_values)
    if n <= 1 or float(np.sum(bc_values)) <= 0:
        return E_MIN
    h_norm = shannon_dispersion(bc_values) / np.log(n)
    return float(np.clip(1.0 - h_norm, E_MIN, E_MAX))


def _get_bc_list(model_name: str, graph) -> list:
    bc_map = get_all_bc(model_name)
    if bc_map:
        return list(bc_map.values())
    bc_by_id = compute_bc_networkx(graph)
    return list(bc_by_id.values())


@dataclass(frozen=True)
class GTRQParams:
    """Sampling distributions for the GT-RQ inputs (sensitivity sweeps vary these)."""
    d_alpha: float = 3.0   # D ~ Beta(3,2), mean 0.6
    d_beta: float = 2.0
    r_alpha: float = 2.0   # R ~ Beta(2,3), mean 0.4 (harder than detection)
    r_beta: float = 3.0
    a_shape: float = 2.0   # A ~ Gamma(2, 1.5), mean ~3 events/year
    a_scale: float = 1.5
    v_alpha: float = 2.0   # V ~ Beta(2,2), mean 0.5
    v_beta: float = 2.0
    i_alpha: float = 2.0   # I ~ Beta(2,3), mean 0.4 (most attacks moderate)
    i_beta: float = 3.0

# One shared default: GTRQParams is frozen, so sharing it cannot leak state.
DEFAULT_PARAMS = GTRQParams()


@dataclass
class GTRQResult:
    model_name: str
    mode: str
    gt_rq_mean: float
    gt_rq_p50: float
    gt_rq_p05: float       # 5th percentile = tail-risk scenario
    risk_var95: float      # VaR at 95th percentile of 1/GT-RQ
    risk_cvar95: float     # CVaR (expected shortfall) above VaR_95
    network_entropy: float  # Shannon dispersion H of BC (back-compat field)
    topological_entropy: float = E_MIN  # E_topo actually used in the denominator
    bc_factor: float = 1.0              # (1 + BC_target) multiplier on λ_eff
    risk_var95_ci: Optional[tuple] = None   # 95% percentile-bootstrap CI
    risk_cvar95_ci: Optional[tuple] = None


def bootstrap_risk_ci(
    risk: np.ndarray,
    n_boot: int = N_BOOT,
    seed: int = SEED,
    level: float = 0.95,
    chunk: int = 100,
) -> tuple:
    """Percentile-bootstrap CIs for (VaR_95, CVaR_95) of a risk sample.

    Returns ((var_lo, var_hi), (cvar_lo, cvar_hi)). Resamples are drawn in
    vectorised chunks to bound memory at chunk × len(risk) floats.
    """
    if n_boot < 1:
        raise ValueError(f"n_boot must be >= 1, got {n_boot}")
    risk = np.asarray(risk, dtype=float)
    if risk.ndim != 1 or len(risk) == 0:
        raise ValueError("risk must be a non-empty 1-D array")
    rng = np.random.default_rng(seed)
    n = len(risk)
    vars_, cvars = np.empty(n_boot), np.empty(n_boot)
    for start in range(0, n_boot, chunk):
        stop = min(start + chunk, n_boot)
        sample = risk[rng.integers(0, n, size=(stop - start, n))]
        v = np.percentile(sample, 95, axis=1)
        tail = sample >= v[:, None]   # never empty: the max is always >= its percentile
        vars_[start:stop] = v
        cvars[start:stop] = (sample * tail).sum(axis=1) / tail.sum(axis=1)
    alpha = (1.0 - level) / 2.0 * 100.0
    q = [alpha, 100.0 - alpha]
    v_lo, v_hi = np.percentile(vars_, q)
    c_lo, c_hi = np.percentile(cvars, q)
    return (float(v_lo), float(v_hi)), (float(c_lo), float(c_hi))


def _draw_risk(
    bc_arr: np.ndarray,
    adversarial: bool,
    n_iter: int,
    seed: int,
    params: GTRQParams,
) -> tuple:
    """Draw one campaign. Returns (gt_rq, risk, bc_factor, e_topo).

    Both arrays come back from one call, because `risk` is not exactly
    invertible from `gt_rq` in floating point. Recovering one from the other
    would shift the published means in the last digits.
    """
    if n_iter < 1:
        raise ValueError(f"n_iter must be >= 1, got {n_iter}")
    rng = np.random.default_rng(seed)

    # Draw order is part of the reproducibility contract — do not reorder.
    D = rng.beta(params.d_alpha, params.d_beta, size=n_iter)
    R = rng.beta(params.r_alpha, params.r_beta, size=n_iter)
    A = rng.gamma(shape=params.a_shape, scale=params.a_scale, size=n_iter)
    V = rng.beta(params.v_alpha, params.v_beta, size=n_iter)
    I = rng.beta(params.i_alpha, params.i_beta, size=n_iter)

    if len(bc_arr) == 0:
        bc_factor = 1.0
    elif adversarial:
        bc_factor = 1.0 + float(np.max(bc_arr))   # Stackelberg: hit the chokepoint
    else:
        bc_factor = 1.0 + float(np.mean(bc_arr))  # random failure: average exposure

    e_topo = topological_entropy(bc_arr)
    # E_topo >= E_MIN > 0 keeps the denominator positive (Lean: GT_RQ_denom_pos),
    # so no epsilon fudge is needed.
    gt_rq = (D * R) / ((A * V * I) * bc_factor + e_topo)
    # D×R can be 0 only on a measure-zero Beta draw; guard the reciprocal anyway.
    risk = 1.0 / np.maximum(gt_rq, 1e-12)
    return gt_rq, risk, bc_factor, e_topo


def simulate_gt_rq(
    bc_values: Sequence[float],
    adversarial: bool = False,
    n_iter: int = N_ITER,
    seed: int = SEED,
    params: GTRQParams = DEFAULT_PARAMS,
    model_name: str = "in_memory",
    n_boot: int = 0,
) -> GTRQResult:
    """The single canonical GT-RQ Monte Carlo kernel.

    Every caller (CLI, scenarios, sensitivity) goes through here so the formula
    cannot drift between modules. `n_boot > 0` adds bootstrap CIs.
    """
    bc_arr = np.asarray(bc_values, dtype=float)
    gt_rq, risk, bc_factor, e_topo = _draw_risk(bc_arr, adversarial, n_iter, seed, params)
    var95, cvar95 = var_at(risk), cvar_at(risk)

    var_ci = cvar_ci = None
    if n_boot > 0:
        var_ci, cvar_ci = bootstrap_risk_ci(risk, n_boot=n_boot,
                                            seed=seed + _BOOT_SEED_OFFSET)

    return GTRQResult(
        model_name=model_name,
        mode="adversarial" if adversarial else "random",
        gt_rq_mean=float(np.mean(gt_rq)),
        gt_rq_p50=float(np.percentile(gt_rq, 50)),
        gt_rq_p05=float(np.percentile(gt_rq, 5)),
        risk_var95=var95,
        risk_cvar95=cvar95,
        network_entropy=shannon_dispersion(bc_arr),
        topological_entropy=e_topo,
        bc_factor=bc_factor,
        risk_var95_ci=var_ci,
        risk_cvar95_ci=cvar_ci,
    )


def run_gt_rq_simulation(
    model_name: str,
    adversarial: bool = False,
    n_iter: int = N_ITER,
    seed: int = SEED,
    n_boot: int = 0,
) -> GTRQResult:
    """Run the canonical kernel on a named graphdb model."""
    graph = load_snapshot(model_name)
    bc_values = _get_bc_list(model_name, graph)
    return simulate_gt_rq(bc_values, adversarial=adversarial, n_iter=n_iter,
                          seed=seed, model_name=model_name, n_boot=n_boot)


def risk_samples(
    model_name: str,
    adversarial: bool = False,
    n_iter: int = N_ITER,
    seed: int = SEED,
    params: GTRQParams = DEFAULT_PARAMS,
) -> np.ndarray:
    """The raw risk draws, before any tail statistic collapses them.

    Exposed so an interval is computed on the same sample the point estimate
    came from. It also lets the two arms be resampled *together*: both are
    seeded identically and drawn in the same order, so they share common
    random numbers and differ only by the targeting factor. Discarding that
    pairing widens the multiplier's interval until it spans 1.0.
    """
    bc_arr = np.asarray(_get_bc_list(model_name, load_snapshot(model_name)), dtype=float)
    return _draw_risk(bc_arr, adversarial, n_iter, seed, params)[1]


def adversarial_multiplier(random_result: GTRQResult, adversarial_result: GTRQResult) -> float:
    """Risk increase from adversarial targeting vs random: CVaR ratio."""
    if random_result.risk_cvar95 <= 0:
        return float("nan")
    return adversarial_result.risk_cvar95 / random_result.risk_cvar95


def adversarial_multiplier_interval(
    model_name: str,
    n_iter: int = N_ITER,
    seed: int = SEED,
    n_resamples: int = DEFAULT_RESAMPLES,
    bootstrap_seed: int = BOOTSTRAP_SEED,
) -> TailEstimate:
    """The CVaR multiplier with a paired bootstrap interval.

    Paired, because both arms come from one seed and one draw order. An
    unpaired resample reports an interval roughly twenty times wider that
    spans 1.0, which would say adversarial targeting might lower tail risk.
    The simulation cannot produce that: the boost only ever raises V and I.
    """
    return paired_ratio_interval(
        risk_samples(model_name, adversarial=False, n_iter=n_iter, seed=seed),
        risk_samples(model_name, adversarial=True, n_iter=n_iter, seed=seed),
        cvar_at, n_resamples=n_resamples, seed=bootstrap_seed)


# Simulation seeds the ensemble runs over. Each costs about four milliseconds,
# so breadth is nearly free here; the expensive part was always the bootstrap.
# 200 seeds puts the 2.5th and 97.5th percentiles on real data rather than on
# an extrapolation from the two extreme draws.
ENSEMBLE_SEEDS: tuple[int, ...] = tuple(range(SEED, SEED + 200))


def multiplier_at_seed(model_name: str, seed: int, n_iter: int = N_ITER) -> float:
    """The CVaR multiplier from one whole simulation run."""
    baseline = risk_samples(model_name, adversarial=False, n_iter=n_iter, seed=seed)
    treatment = risk_samples(model_name, adversarial=True, n_iter=n_iter, seed=seed)
    denominator = cvar_at(baseline)
    return float(cvar_at(treatment) / denominator) if denominator else float("nan")


def adversarial_multiplier_ensemble(
    model_name: str,
    n_iter: int = N_ITER,
    seeds: tuple[int, ...] = ENSEMBLE_SEEDS,
) -> TailEstimate:
    """The CVaR multiplier with an interval that re-runs the simulation.

    `adversarial_multiplier_interval` resamples one draw, so it cannot see how
    the multiplier moves from one seed to the next. On 200 held-out seeds it
    holds 67-79% of them, where a 95% interval should hold about 95%. This runs
    the simulation at each seed instead and reports where the results fall; on
    the same held-out seeds it holds 93-95%.

    Prefer this for anything published. Keep the bootstrap for the question it
    does answer: how much of the interval is sampling error within one run.
    """
    return ensemble_interval(
        [multiplier_at_seed(model_name, s, n_iter) for s in seeds], seeds=seeds)


def cvar_interval(
    model_name: str,
    adversarial: bool = False,
    n_iter: int = N_ITER,
    seed: int = SEED,
    n_resamples: int = DEFAULT_RESAMPLES,
    bootstrap_seed: int = BOOTSTRAP_SEED,
) -> TailEstimate:
    """Interval on one arm's CVaR, so the report can stop implying precision."""
    return tail_interval(
        risk_samples(model_name, adversarial, n_iter, seed),
        cvar_at, n_resamples=n_resamples, seed=bootstrap_seed)


def _fmt_ci(ci: Optional[tuple]) -> str:
    return f"[{ci[0]:.3f}, {ci[1]:.3f}]" if ci else "n/a"


def print_report(random_r: GTRQResult, adv_r: GTRQResult,
                 interval: TailEstimate | None = None) -> None:
    """Print the GT-RQ summary, with the multiplier's interval when given."""
    mult = adversarial_multiplier(random_r, adv_r)
    print(f"\n{'='*65}")
    print(f"GT-RQ — {random_r.model_name.upper()}")
    print(f"{'='*65}")
    print(f"  Shannon BC dispersion H:      {random_r.network_entropy:.3f}")
    print(f"  Topological entropy E_topo:   {random_r.topological_entropy:.3f}")
    print(f"  {'Mode':<12} {'(1+BC)':>7} {'GT-RQ mean':>11} {'GT-RQ p50':>10} "
          f"{'VaR_95 risk':>12} {'CVaR_95 risk':>13}")
    print(f"  {'-'*69}")
    for r in (random_r, adv_r):
        print(f"  {r.mode:<12} {r.bc_factor:>7.3f} {r.gt_rq_mean:>11.3f} {r.gt_rq_p50:>10.3f} "
              f"{r.risk_var95:>12.3f} {r.risk_cvar95:>13.3f}")
        print(f"  {'':<12} {'95% CI':>7} {'':>11} {'':>10} "
              f"{_fmt_ci(r.risk_var95_ci):>12} {_fmt_ci(r.risk_cvar95_ci):>13}")

    # The book's 3–30× figure is the Stackelberg attack-*probability* ratio
    # P(targeted)/P(random); this is the GT-RQ CVaR *severity* ratio — a
    # different quantity, so it is reported, not gated.
    if interval is None:
        print(f"\n  Adversarial CVaR severity multiplier: {mult:.2f}×")
    else:
        # An ensemble counts whole simulation runs; a bootstrap counts
        # resamples of one run. Labelling both "resamples" hid the difference
        # that matters, which is what the interval can and cannot see.
        unit = ("simulation seeds" if interval.method == "ensemble"
                else "resamples, paired")
        print(f"\n  Adversarial CVaR severity multiplier: {mult:.2f}× "
              f"[{interval.low:.2f}, {interval.high:.2f}] "
              f"({int(100 * interval.level)}% {interval.method}, "
              f"{interval.n_resamples} {unit})")
        verdict = ("excludes 1.0, so the increase is not sampling noise"
                   if interval.low > 1.0 else
                   "SPANS 1.0 — this simulation cannot separate adversarial "
                   "targeting from random targeting")
        print(f"  {verdict}")


def result_to_dict(r: GTRQResult) -> dict:
    """JSON-ready view of a result (tuples become [lo, hi] lists)."""
    from dataclasses import asdict
    d = asdict(r)
    for k in ("risk_var95_ci", "risk_cvar95_ci"):
        d[k] = list(d[k]) if d[k] is not None else None
    return d


MODELS = [
    "steves_utility",
    "steves_utility_no_steve",
    "chemical_facility",
    "water_flat",
    "water_vlan",
]


def main(argv: Optional[list] = None) -> int:
    import argparse
    import json

    ap = argparse.ArgumentParser(description=__doc__.splitlines()[1])
    ap.add_argument("--n-boot", type=int, default=N_BOOT,
                    help="bootstrap resamples for VaR/CVaR CIs (0 disables)")
    ap.add_argument("--json", type=Path, default=None,
                    help="write per-model results (incl. CIs) to this JSON file")
    args = ap.parse_args(argv)

    report: dict = {"seed": SEED, "n_iter": N_ITER, "n_boot": args.n_boot, "models": {}}
    failures = []
    for model in MODELS:
        try:
            rand_r = run_gt_rq_simulation(model, adversarial=False, n_boot=args.n_boot)
            adv_r = run_gt_rq_simulation(model, adversarial=True, n_boot=args.n_boot)
            # The ensemble, not the bootstrap: the bootstrap resamples one
            # draw and cannot see seed-to-seed variation.
            interval = adversarial_multiplier_ensemble(model)
        except (FileNotFoundError, KeyError, ValueError) as e:
            print(f"\n{model}: ERROR — {e}", file=sys.stderr)
            failures.append(model)
            continue
        print_report(rand_r, adv_r, interval)
        report["models"][model] = {
            "random": result_to_dict(rand_r),
            "adversarial": result_to_dict(adv_r),
            "cvar_severity_multiplier": adversarial_multiplier(rand_r, adv_r),
        }

    print(f"\n{'='*65}")
    print("ADVERSARIAL CVaR SEVERITY MULTIPLIER SUMMARY")
    print(f"{'='*65}")
    for model, m in report["models"].items():
        print(f"  {model:<40} {m['cvar_severity_multiplier']:>6.2f}×")

    if args.json:
        args.json.parent.mkdir(parents=True, exist_ok=True)
        args.json.write_text(json.dumps(report, indent=2))
        print(f"\n  results written → {args.json}")

    # A model that fails to run must fail `make simulate-check`, not vanish.
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
