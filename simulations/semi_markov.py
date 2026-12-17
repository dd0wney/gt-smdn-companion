"""
Four-state semi-Markov simulation (Appendix B, Semi-Markov Decision Network Extension).

    Operational -> Degraded -> Compromised -> Failed
                <-          <-

Two questions, two readings of the same graph:
  * Availability: with failures repaired before they become permanent (Compromised
    always returns to Degraded), what share of time is the system Operational?
    Depends on dwell times only through their means.
  * Reliability: with Failed absorbing, when does it fail? The mean depends only on
    mean dwell times, but P(failed by day t) depends on their whole distribution.

Dwell times are Weibull. shape = 1 is the memoryless (ordinary Markov) case; below 1
mixes many short stays with a few very long ones; above 1 clusters around the mean.

All default parameters are ILLUSTRATIVE, not fitted to incident data.
"""
import sys
from dataclasses import dataclass
from math import gamma, inf, isfinite

import numpy as np

SEED = 42
N_ITER = 10_000
REPORT_DAYS = (30, 90, 365)

OPERATIONAL, DEGRADED, COMPROMISED, FAILED = range(4)


@dataclass(frozen=True)
class SemiMarkovParams:
    mean_dwell_days: tuple = (60.0, 20.0, 94.0)  # Operational, Degraded, Compromised
    p_recover_from_degraded: float = 0.7         # otherwise -> Compromised
    p_fail_from_compromised: float = 0.4         # otherwise -> Degraded
    shape: float = 1.0                           # Weibull shape, shared by all states

    def __post_init__(self):
        if len(self.mean_dwell_days) != 3 or not all(0 < m < inf for m in self.mean_dwell_days):
            raise ValueError(f"mean_dwell_days needs three positive values, got {self.mean_dwell_days}")
        # Strict bounds: outside them failure is unreachable or a state is never visited.
        if not 0 < self.p_recover_from_degraded < 1:
            raise ValueError(f"p_recover_from_degraded must be in (0, 1), got {self.p_recover_from_degraded}")
        if not 0 < self.p_fail_from_compromised <= 1:
            raise ValueError(f"p_fail_from_compromised must be in (0, 1], got {self.p_fail_from_compromised}")
        if not 0 < self.shape < inf:
            raise ValueError(f"shape must be positive, got {self.shape}")


def gt_rq_to_secure_share(gt_rq: float) -> float:
    """Long-run share of time secure when GT-RQ is the odds of being secure (Lean: secureShare_eq).

    Needs mu and lambda to be genuine monthly rates. The gt_rq.py kernel uses
    dimensionless factors, so do not apply this to its output.
    """
    if not (isfinite(gt_rq) and gt_rq > 0):
        raise ValueError(f"gt_rq must be positive and finite, got {gt_rq}")
    return gt_rq / (1.0 + gt_rq)


def exact_operational_share(p: SemiMarkovParams) -> float:
    """Operational share of time in the failure-free chain (Lean: fourState_odds)."""
    m_o, m_d, m_c = p.mean_dwell_days
    a = p.p_recover_from_degraded
    return a * m_o / (a * m_o + m_d + (1 - a) * m_c)


def exact_mttf(p: SemiMarkovParams) -> float:
    """Mean days from Operational to Failed (Lean: Euclid.BookSM.mttfO)."""
    m_o, m_d, m_c = p.mean_dwell_days
    a, b, e = p.p_recover_from_degraded, 1 - p.p_recover_from_degraded, p.p_fail_from_compromised
    return m_o + (m_d + a * m_o + b * m_c) / (b * e)


def _draw_dwell(p: SemiMarkovParams, states: np.ndarray, rng: np.random.Generator) -> np.ndarray:
    # Scale chosen so every shape has the same mean: only the spread differs.
    scale = np.array(p.mean_dwell_days) / gamma(1 + 1 / p.shape)
    return scale[states] * rng.weibull(p.shape, size=len(states))


def _next_state(p: SemiMarkovParams, states: np.ndarray, p_fail: float, rng: np.random.Generator) -> np.ndarray:
    u = rng.random(len(states))
    from_degraded = np.where(u < p.p_recover_from_degraded, OPERATIONAL, COMPROMISED)
    from_compromised = np.where(u < p_fail, FAILED, DEGRADED)
    return np.select([states == OPERATIONAL, states == DEGRADED], [DEGRADED, from_degraded], from_compromised)


def simulate_time_to_failure(p: SemiMarkovParams, n_iter: int = N_ITER, seed: int = SEED) -> np.ndarray:
    """Days from Operational to Failed, one entry per simulated system."""
    if n_iter < 1:
        raise ValueError(f"n_iter must be >= 1, got {n_iter}")
    rng = np.random.default_rng(seed)
    states = np.full(n_iter, OPERATIONAL)
    elapsed = np.zeros(n_iter)
    while len(live := np.flatnonzero(states != FAILED)):
        elapsed[live] += _draw_dwell(p, states[live], rng)
        states[live] = _next_state(p, states[live], p.p_fail_from_compromised, rng)
    return elapsed


def simulate_operational_share(
    p: SemiMarkovParams, n_iter: int = 1_000, horizon_days: float = 60_000.0, seed: int = SEED
) -> float:
    """Average share of the horizon spent Operational in the failure-free chain."""
    if n_iter < 1 or horizon_days <= 0:
        raise ValueError(f"need n_iter >= 1 and horizon_days > 0, got {n_iter}, {horizon_days}")
    rng = np.random.default_rng(seed)
    states = np.full(n_iter, OPERATIONAL)
    elapsed, operational = np.zeros(n_iter), np.zeros(n_iter)
    while len(live := np.flatnonzero(elapsed < horizon_days)):
        dwell = np.minimum(_draw_dwell(p, states[live], rng), horizon_days - elapsed[live])
        operational[live] += dwell * (states[live] == OPERATIONAL)
        elapsed[live] += dwell
        states[live] = _next_state(p, states[live], 0.0, rng)
    return float(operational.mean() / horizon_days)


def failure_probability(times: np.ndarray, days: float) -> float:
    """Share of simulated systems that have failed by `days`."""
    return float(np.mean(times <= days))


def main() -> int:
    print("Four-state semi-Markov model (ILLUSTRATIVE parameters, not fitted to incidents)")
    base = SemiMarkovParams()
    print(f"  exact long-run share Operational: {exact_operational_share(base):.1%}   exact MTTF: {exact_mttf(base):.0f} days")
    print(f"  {'shape':>5} {'oper.':>9} {'MTTF':>6} " + " ".join(f"{f'P(<={d}d)':>9}" for d in REPORT_DAYS))
    for shape in (0.5, 1.0, 3.0):
        p = SemiMarkovParams(shape=shape)
        times = simulate_time_to_failure(p, n_iter=400_000)
        risks = " ".join(f"{failure_probability(times, d):>9.1%}" for d in REPORT_DAYS)
        print(f"  {shape:>5} {simulate_operational_share(p):>9.1%} {times.mean():>6.0f} {risks}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
