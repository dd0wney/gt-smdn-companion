"""
DER and HEMR metric Monte Carlo simulations (Chapter 12 / GT-SMDN).

DER (Detection-to-Entropy Ratio):
  DER = Time_to_Detect / Time_to_Critical_Entropy
  Target: DER < 1.0  (detect before entropy reaches critical threshold)

HEMR (Human Element Management Rate):
  HEMR = (Arrivals + Departures + Role_Changes) / Critical_Staff × 100
  Threshold: > 15% signals organisational chaos
"""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).parent))

import numpy as np
from dataclasses import dataclass
from loader import load_snapshot
from bc import get_all_bc, compute_bc_networkx

SEED = 42
N_ITER = 10_000
BC_CRITICAL_THRESHOLD = 0.05   # nodes with BC > this are "critical staff"
HEMR_CHAOS_THRESHOLD = 15.0    # % above which is organisational chaos (per quarter)
# The threshold is calibrated on a quarterly window (Chapter 12 worked example),
# so the default horizon is one quarter rather than a year.
HEMR_DEFAULT_MONTHS = 3


@dataclass
class DERResult:
    model_name: str
    t_detect_mean_days: float
    t_critical_mean_days: float
    der_mean: float
    der_p50: float
    der_p95: float
    pct_unsafe: float    # fraction of iterations where DER > 1 (too slow)


@dataclass
class HEMRResult:
    model_name: str
    critical_staff_count: int
    hemr_mean: float
    hemr_p50: float
    hemr_p95: float
    pct_above_chaos: float   # fraction where HEMR > 15%
    months: int = HEMR_DEFAULT_MONTHS
    small_denominator: bool = False  # one event alone exceeds the threshold


def _critical_staff_count(model_name: str, graph) -> int:
    """Count human nodes with BC above the critical threshold."""
    bc_map = get_all_bc(model_name)
    if not bc_map:
        bc_by_id = compute_bc_networkx(graph)
        node_map = {n.id: n for n in graph.nodes}
        bc_map = {node_map[nid].name: v for nid, v in bc_by_id.items() if nid in node_map}
    human_names = {n.name for n in graph.nodes if n.node_type == "human"}
    return sum(1 for name, bc in bc_map.items()
               if name in human_names and bc > BC_CRITICAL_THRESHOLD)


def _entropy_concentration(model_name: str, graph) -> float:
    """Herfindahl-style BC concentration: higher = fewer dominant nodes = faster entropy."""
    bc_map = get_all_bc(model_name)
    if not bc_map:
        bc_by_id = compute_bc_networkx(graph)
        node_map = {n.id: n for n in graph.nodes}
        bc_map = {node_map[nid].name: v for nid, v in bc_by_id.items() if nid in node_map}
    if not bc_map:
        return 0.5
    values = np.array(list(bc_map.values()))
    total = values.sum()
    if total <= 0:
        return 0.5
    shares = values / total
    return float(np.sum(shares ** 2))  # Herfindahl index: 0=dispersed, 1=monopoly


def run_der_simulation(
    model_name: str,
    n_iter: int = N_ITER,
    seed: int = SEED,
) -> DERResult:
    graph = load_snapshot(model_name)
    rng = np.random.default_rng(seed)
    concentration = _entropy_concentration(model_name, graph)

    # T_detect: time to detect a breach (days)
    # Lognormal: mean ~14 days, sigma reflects detection maturity variability
    t_detect = rng.lognormal(mean=np.log(14), sigma=0.8, size=n_iter)

    # T_critical: time until network entropy becomes unmanageable
    # Inversely scaled by BC concentration — concentrated networks fail faster
    # Base mean: 45 days; reduced proportionally to concentration (0–1)
    base_critical_days = 45.0
    effective_critical = base_critical_days * (1.0 - 0.6 * concentration)
    t_critical = rng.lognormal(
        mean=np.log(max(effective_critical, 5.0)), sigma=0.5, size=n_iter
    )

    der = t_detect / np.maximum(t_critical, 0.1)

    return DERResult(
        model_name=model_name,
        t_detect_mean_days=float(np.mean(t_detect)),
        t_critical_mean_days=float(np.mean(t_critical)),
        der_mean=float(np.mean(der)),
        der_p50=float(np.percentile(der, 50)),
        der_p95=float(np.percentile(der, 95)),
        pct_unsafe=float(np.mean(der > 1.0)),
    )


# Annual Poisson intensities for staff-turnover events in critical roles.
HEMR_ANNUAL_RATES = {"arrivals": 2.0, "departures": 2.0, "role_changes": 1.0}


def single_event_exceeds_threshold(critical_staff: int) -> bool:
    """True when one staff event alone crosses the chaos threshold.

    For such small teams pct_above_chaos reduces to P(any event), so it does
    not discriminate between models; reports flag it rather than hide it.
    """
    return 100.0 / max(critical_staff, 1) > HEMR_CHAOS_THRESHOLD


def hemr_event_counts(months: int = HEMR_DEFAULT_MONTHS, n_iter: int = N_ITER, seed: int = SEED) -> np.ndarray:
    """Sampled staff events (arrivals + departures + role changes) over `months`.

    Annual rates are scaled by months/12 — a Poisson process's count over a
    window is Poisson with rate × window length. Draw order is fixed, so
    months=12 reproduces the original annual stream exactly.
    """
    if months <= 0:
        raise ValueError(f"months must be positive, got {months}")
    rng = np.random.default_rng(seed)
    scale = months / 12.0
    arrivals = rng.poisson(lam=HEMR_ANNUAL_RATES["arrivals"] * scale, size=n_iter)
    departures = rng.poisson(lam=HEMR_ANNUAL_RATES["departures"] * scale, size=n_iter)
    role_changes = rng.poisson(lam=HEMR_ANNUAL_RATES["role_changes"] * scale, size=n_iter)
    return arrivals + departures + role_changes


def run_hemr_simulation(
    model_name: str,
    months: int = HEMR_DEFAULT_MONTHS,
    n_iter: int = N_ITER,
    seed: int = SEED,
) -> HEMRResult:
    graph = load_snapshot(model_name)
    critical_staff = max(_critical_staff_count(model_name, graph), 1)
    events = hemr_event_counts(months=months, n_iter=n_iter, seed=seed)
    hemr = events / critical_staff * 100.0

    return HEMRResult(
        model_name=model_name,
        critical_staff_count=critical_staff,
        hemr_mean=float(np.mean(hemr)),
        hemr_p50=float(np.percentile(hemr, 50)),
        hemr_p95=float(np.percentile(hemr, 95)),
        pct_above_chaos=float(np.mean(hemr > HEMR_CHAOS_THRESHOLD)),
        months=months,
        small_denominator=single_event_exceeds_threshold(critical_staff),
    )


def print_der_report(result: DERResult) -> None:
    status = "SAFE" if result.pct_unsafe < 0.5 else "AT RISK"
    print(f"\n{'='*60}")
    print(f"DER — {result.model_name.upper()}  [{status}]")
    print(f"{'='*60}")
    print(f"  T_detect mean:     {result.t_detect_mean_days:>7.1f} days")
    print(f"  T_critical mean:   {result.t_critical_mean_days:>7.1f} days")
    print(f"  DER mean:          {result.der_mean:>7.3f}  (target < 1.0)")
    print(f"  DER p50:           {result.der_p50:>7.3f}")
    print(f"  DER p95:           {result.der_p95:>7.3f}")
    print(f"  % iterations DER>1 (unsafe): {result.pct_unsafe:.1%}")


def print_hemr_report(result: HEMRResult) -> None:
    status = "STABLE" if result.pct_above_chaos < 0.5 else "CHAOS RISK"
    print(f"\n{'='*60}")
    print(f"HEMR — {result.model_name.upper()}  [{status}]")
    print(f"{'='*60}")
    print(f"  Critical staff:    {result.critical_staff_count}")
    print(f"  HEMR mean:         {result.hemr_mean:>7.1f}%  (threshold: {HEMR_CHAOS_THRESHOLD}%)")
    print(f"  HEMR p50:          {result.hemr_p50:>7.1f}%")
    print(f"  HEMR p95:          {result.hemr_p95:>7.1f}%")
    print(f"  % iterations above chaos threshold: {result.pct_above_chaos:.1%}"
          f"  (window: {result.months} months)")
    if result.small_denominator:
        print(f"  ⚠ {result.critical_staff_count} critical staff: a single event exceeds "
              f"{HEMR_CHAOS_THRESHOLD}%, so this fraction is just P(any event)")


if __name__ == "__main__":
    models = [
        "steves_utility",
        "steves_utility_no_steve",
        "chemical_facility",
        "water_flat",
    ]
    for model in models:
        try:
            der = run_der_simulation(model)
            hemr = run_hemr_simulation(model)
            print_der_report(der)
            print_hemr_report(hemr)
        except Exception as e:
            print(f"\n{model}: ERROR — {e}")
