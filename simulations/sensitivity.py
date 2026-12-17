"""
Task 8.6 — One-at-a-time parameter sensitivity analysis.

For each key parameter: run at nominal, ±25%, ±50%.
Reports output movement for cascade P_mean, VaR₉₅, CVaR₉₅, adversarial
multiplier. Flags parameters where ±25% perturbation produces >50% output
change (high-sensitivity; requires explicit methodology defence).

Outputs: output/simulations/sensitivity_table.csv
"""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).parent))

import csv
import numpy as np
from dataclasses import dataclass
from loader import load_snapshot, GRAPHDB_PATH
from bc import get_all_bc
from gt_rq import run_gt_rq_simulation, adversarial_multiplier
from metadata import make_metadata

SEED = 42
N_ITER = 5_000          # lighter run for sensitivity sweeps
MODEL = "steves_utility"
OUTPUT_DIR = Path(__file__).parent.parent / "output" / "simulations"
HIGH_SENSITIVITY_THRESHOLD = 0.50   # 50% output swing flags as high-sensitivity


@dataclass
class SensitivityRow:
    parameter: str
    perturbation: str    # "nominal", "+25%", "-25%", "+50%", "-50%"
    pct_change: float    # relative to perturbation magnitude
    output_metric: str
    nominal_value: float
    perturbed_value: float
    abs_change: float
    pct_output_change: float
    high_sensitivity: bool


# ── Cascade sensitivity ─────────────────────────────────────────────────────

def _cascade_top_p_mean(beta_mode: float, sigma_mode: float, d_max: int,
                        bc: float, k: int, rng: np.random.Generator) -> float:
    from cascade import BETA_MIN, BETA_MAX, SIGMA_MIN, SIGMA_MAX, D_MIN
    beta_mode = np.clip(beta_mode, BETA_MIN + 0.01, BETA_MAX - 0.01)
    sigma_mode = np.clip(sigma_mode, SIGMA_MIN + 0.01, SIGMA_MAX - 0.01)
    beta = rng.triangular(BETA_MIN, beta_mode, BETA_MAX, size=N_ITER)
    d = rng.integers(D_MIN, max(d_max, D_MIN + 1) + 1, size=N_ITER)
    sigma = rng.triangular(SIGMA_MIN, sigma_mode, SIGMA_MAX, size=N_ITER)
    return float(np.mean(np.clip(bc * (beta ** d) * (1 - (1 - sigma) ** k), 0, 1)))


def sweep_cascade() -> list:
    graph = load_snapshot(MODEL)
    bc_map = get_all_bc(MODEL)
    steve = next(n for n in graph.nodes if n.name == "Steve")
    bc = bc_map.get("Steve", 0.668)
    degree = sum(1 for e in graph.edges
                 if e.from_id == steve.id or e.to_id == steve.id)

    from cascade import BETA_MODE, SIGMA_MODE, D_MAX
    nominal_params = {"BETA_MODE": BETA_MODE, "SIGMA_MODE": SIGMA_MODE, "D_MAX": D_MAX}
    perturbations = [-0.50, -0.25, 0.00, +0.25, +0.50]
    rows = []

    for param_name in ("BETA_MODE", "SIGMA_MODE"):
        nominal = nominal_params[param_name]
        rng_nominal = np.random.default_rng(SEED)
        p_nominal = _cascade_top_p_mean(
            nominal_params["BETA_MODE"], nominal_params["SIGMA_MODE"],
            nominal_params["D_MAX"], bc, degree, rng_nominal)

        for pct in perturbations:
            label = f"{pct:+.0%}" if pct != 0 else "nominal"
            perturbed = nominal * (1 + pct)
            rng = np.random.default_rng(SEED)
            kwargs = dict(nominal_params)
            kwargs[param_name] = perturbed
            p = _cascade_top_p_mean(
                kwargs["BETA_MODE"], kwargs["SIGMA_MODE"],
                kwargs["D_MAX"], bc, degree, rng)
            abs_chg = p - p_nominal
            pct_chg = abs_chg / max(abs(p_nominal), 1e-9)
            rows.append(SensitivityRow(
                parameter=param_name,
                perturbation=label,
                pct_change=pct,
                output_metric="cascade_p_mean_top_node",
                nominal_value=p_nominal,
                perturbed_value=p,
                abs_change=abs_chg,
                pct_output_change=pct_chg,
                high_sensitivity=abs(pct) == 0.25 and abs(pct_chg) > HIGH_SENSITIVITY_THRESHOLD,
            ))
    return rows


# ── GT-RQ sensitivity ───────────────────────────────────────────────────────

def _gt_rq_metrics(d_alpha, d_beta, r_alpha, r_beta,
                   a_shape, a_scale, v_alpha, v_beta) -> tuple:
    """Returns (gt_rq_mean, var95, cvar95, adv_mult) for modified parameter set."""
    from gt_rq import GTRQParams, simulate_gt_rq

    bc_values = list(get_all_bc(MODEL).values())
    params = GTRQParams(d_alpha=d_alpha, d_beta=d_beta, r_alpha=r_alpha, r_beta=r_beta,
                        a_shape=a_shape, a_scale=a_scale, v_alpha=v_alpha, v_beta=v_beta)
    rand_r = simulate_gt_rq(bc_values, adversarial=False, n_iter=N_ITER, seed=SEED,
                            params=params, model_name=MODEL)
    adv_r = simulate_gt_rq(bc_values, adversarial=True, n_iter=N_ITER, seed=SEED,
                           params=params, model_name=MODEL)
    return (rand_r.gt_rq_mean, rand_r.risk_var95, rand_r.risk_cvar95,
            adv_r.risk_cvar95 / max(rand_r.risk_cvar95, 1e-9))


def sweep_gt_rq() -> list:
    nominal = dict(d_alpha=3, d_beta=2, r_alpha=2, r_beta=3,
                   a_shape=2.0, a_scale=1.5, v_alpha=2, v_beta=2)
    gt_rq_nom, var_nom, cvar_nom, mult_nom = _gt_rq_metrics(**nominal)

    param_ranges = {
        "D_alpha (detection shape)": ("d_alpha", 3.0),
        "R_alpha (remediation shape)": ("r_alpha", 2.0),
        "A_shape (attack frequency)": ("a_shape", 2.0),
        "V_alpha (vulnerability shape)": ("v_alpha", 2.0),
    }
    perturbations = [-0.50, -0.25, 0.00, +0.25, +0.50]
    metrics = [
        ("gt_rq_mean", gt_rq_nom),
        ("risk_var95", var_nom),
        ("risk_cvar95", cvar_nom),
        ("adversarial_mult", mult_nom),
    ]
    rows = []
    for label, (key, nominal_val) in param_ranges.items():
        for pct in perturbations:
            pert_label = f"{pct:+.0%}" if pct != 0 else "nominal"
            params = dict(nominal)
            params[key] = nominal_val * (1 + pct)
            gt_rq_p, var_p, cvar_p, mult_p = _gt_rq_metrics(**params)
            for metric_name, metric_nom in metrics:
                perturbed_val = {"gt_rq_mean": gt_rq_p, "risk_var95": var_p,
                                 "risk_cvar95": cvar_p, "adversarial_mult": mult_p}[metric_name]
                abs_chg = perturbed_val - metric_nom
                pct_chg = abs_chg / max(abs(metric_nom), 1e-9)
                rows.append(SensitivityRow(
                    parameter=label,
                    perturbation=pert_label,
                    pct_change=pct,
                    output_metric=metric_name,
                    nominal_value=metric_nom,
                    perturbed_value=perturbed_val,
                    abs_change=abs_chg,
                    pct_output_change=pct_chg,
                    high_sensitivity=abs(pct) == 0.25 and abs(pct_chg) > HIGH_SENSITIVITY_THRESHOLD,
                ))
    return rows


def write_csv(rows: list) -> Path:
    OUTPUT_DIR.mkdir(parents=True, exist_ok=True)
    path = OUTPUT_DIR / "sensitivity_table.csv"
    fields = ["parameter", "perturbation", "pct_change", "output_metric",
              "nominal_value", "perturbed_value", "abs_change",
              "pct_output_change", "high_sensitivity"]
    with path.open("w", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=fields)
        writer.writeheader()
        for r in rows:
            d = {k: getattr(r, k) for k in fields}
            d["pct_output_change"] = f"{d['pct_output_change']:.4f}"
            d["high_sensitivity"] = "YES" if d["high_sensitivity"] else ""
            writer.writerow(d)
    return path


def run_sensitivity() -> Path:
    print("Running sensitivity analysis...")
    rows = sweep_cascade() + sweep_gt_rq()

    high_sens = [r for r in rows if r.high_sensitivity]
    print(f"\n  Total rows: {len(rows)}")
    if high_sens:
        print(f"  HIGH-SENSITIVITY parameters (±25% causes >50% output change):")
        seen = set()
        for r in high_sens:
            key = (r.parameter, r.output_metric)
            if key not in seen:
                seen.add(key)
                print(f"    ✗ {r.parameter} → {r.output_metric}")
    else:
        print(f"  ✓ No high-sensitivity parameters found at ±25% perturbation.")

    path = write_csv(rows)
    print(f"\n  Written → {path.name}")
    return path


if __name__ == "__main__":
    run_sensitivity()
