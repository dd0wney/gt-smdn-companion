"""Tail-risk estimators, and honest intervals around them.

VaR and CVaR with bootstrap intervals, so a reader can tell a real difference
from sampling noise. `gt_rq.py`, `sensitivity.py` and `scenarios.py` share this
module.

Two decisions carry the result.

**Resample the whole sample, never the tail alone.** The obvious mistake is to
resample the values above VaR, because the statistic is about the tail. That
holds the VaR threshold fixed at a value which is itself an estimate, and it
under-covers badly. `tail_only_interval` implements the mistake deliberately so
the test suite can prove the correct estimator differs from it.

**Pair the resample when comparing two arms.** `run_gt_rq_simulation` seeds the
random and adversarial arms with the same integer and draws in the same order,
so they share common random numbers and differ only by the adversarial boost.
Resampling them independently discards that structure and widens the interval
until it spans 1.0 -- which reports that adversarial targeting may *lower* tail
risk, a conclusion the simulation cannot produce by construction.

Everything here takes a plain array. Nothing loads a graph, so the tests need no
snapshot from the sibling `graphdb` checkout.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from typing import Callable

import numpy as np
from scipy.stats import bootstrap

# The data seed is 42 across the simulations. The resampler gets its own, so a
# change to one never silently moves the other.
BOOTSTRAP_SEED = 4242
DEFAULT_RESAMPLES = 2000
DEFAULT_LEVEL = 0.95
DEFAULT_Q = 95

Statistic = Callable[[np.ndarray], float]


@dataclass(frozen=True)
class TailEstimate:
    """A point estimate with the interval and the settings that produced it.

    Carrying the settings is not decoration. An interval whose resample count,
    method and seed are unrecorded cannot be reproduced, and an unreproducible
    interval is a decoration.

    The two methods need different settings, so both are here rather than one
    field carrying whichever is meant.

    * A bootstrap resamples one draw. `seed` and `n_resamples` reproduce it.
    * An ensemble re-runs the simulation. `seeds` reproduces it, and there is no
      single resampler seed, so `seed` is None. Writing 0 there recorded a
      number that reproduced nothing.

    `n_resamples` counts the values the interval was computed from under either
    method: resamples for a bootstrap, simulation runs for an ensemble.
    """

    point: float
    low: float
    high: float
    method: str
    n_resamples: int
    seed: int | None
    level: float = DEFAULT_LEVEL
    seeds: tuple[int, ...] = ()

    @property
    def half_width(self) -> float:
        return (self.high - self.low) / 2.0

    @property
    def relative_half_width(self) -> float:
        return self.half_width / abs(self.point) if self.point else float("inf")

    def excludes(self, value: float) -> bool:
        """True when `value` lies outside the interval, so a claim survives."""
        return not (self.low <= value <= self.high)

    def as_dict(self) -> dict:
        """Everything a reader needs to recompute this interval.

        Figure metadata records this rather than restating the fields by hand,
        because a hand-written copy drifts from the estimate it describes.
        """
        return {
            "point": self.point, "low": self.low, "high": self.high,
            "method": self.method, "n_resamples": self.n_resamples,
            "seed": self.seed, "level": self.level,
            "seeds": list(self.seeds),
        }

    def __str__(self) -> str:
        return f"{self.point:.4g} [{self.low:.4g}, {self.high:.4g}]"


# ------------------------------------------------- point estimators


def var_at(samples, q: float = DEFAULT_Q) -> float:
    """Value at Risk: the q-th percentile of the loss distribution."""
    return float(np.percentile(np.asarray(samples, dtype=float), q))


def cvar_at(samples, q: float = DEFAULT_Q) -> float:
    """Conditional Value at Risk: the mean loss at or above the q-th percentile.

    Falls back to VaR when the tail is empty, which reproduces exactly what
    `gt_rq.py` did before this module existed.
    """
    arr = np.asarray(samples, dtype=float)
    threshold = var_at(arr, q)
    tail = arr[arr >= threshold]
    return float(np.mean(tail)) if tail.size else threshold


# ------------------------------------------------- intervals


def _interval(data: tuple, statistic, *, level: float, n_resamples: int,
              seed: int, method: str, paired: bool, point: float) -> TailEstimate:
    """Run scipy's bootstrap, degrading BCa to percentile when it cannot run.

    BCa needs a jackknife. On a degenerate sample -- every value identical, or
    a statistic with zero variance -- the acceleration term divides by zero and
    scipy raises. Percentile has no such step, so it is the honest fallback.
    """
    kwargs = dict(confidence_level=level, n_resamples=n_resamples,
                  random_state=np.random.default_rng(seed), paired=paired,
                  vectorized=False)
    try:
        res = bootstrap(data, statistic, method=method, **kwargs)
        low, high = float(res.confidence_interval.low), float(res.confidence_interval.high)
        used = method
        if not (np.isfinite(low) and np.isfinite(high)):
            raise ValueError("non-finite interval")
    except Exception:
        res = bootstrap(data, statistic, method="percentile", **kwargs)
        low, high = float(res.confidence_interval.low), float(res.confidence_interval.high)
        used = "percentile"

    # A degenerate sample can return a zero-width interval that excludes the
    # point by a rounding step. Widening to include the point is honest: the
    # point is the best estimate and cannot sit outside its own interval.
    return TailEstimate(point=point, low=min(low, point), high=max(high, point),
                        method=used, n_resamples=n_resamples, seed=seed, level=level)


def tail_interval(samples, statistic: Statistic = cvar_at, *,
                  level: float = DEFAULT_LEVEL,
                  n_resamples: int = DEFAULT_RESAMPLES,
                  seed: int = BOOTSTRAP_SEED,
                  method: str = "BCa") -> TailEstimate:
    """Bootstrap interval for a tail statistic, resampling the whole sample.

    The Monte Carlo iterations are independent draws by construction, so the
    ordinary non-parametric bootstrap applies. The VaR threshold is recomputed
    inside every resample, which is the part `tail_only_interval` gets wrong.
    """
    arr = np.asarray(samples, dtype=float)
    return _interval((arr,), statistic, level=level, n_resamples=n_resamples,
                     seed=seed, method=method, paired=False,
                     point=float(statistic(arr)))


def tail_only_interval(samples, statistic: Statistic = cvar_at, *,
                       level: float = DEFAULT_LEVEL,
                       n_resamples: int = DEFAULT_RESAMPLES,
                       seed: int = BOOTSTRAP_SEED,
                       method: str = "BCa") -> TailEstimate:
    """**Deliberately wrong.** Resamples only the values above VaR.

    This is not a utility. It exists so the suite can measure that the correct
    estimator behaves differently, which is the only way to know the coverage
    number means anything. Holding the threshold fixed at a sample estimate
    throws away the uncertainty in the threshold itself, and the interval comes
    out too narrow.

    Do not call this from production code.
    """
    arr = np.asarray(samples, dtype=float)
    tail = arr[arr >= var_at(arr, DEFAULT_Q)]
    if tail.size < 3:
        return tail_interval(arr, statistic, level=level,
                             n_resamples=n_resamples, seed=seed, method=method)
    return _interval((tail,), np.mean, level=level, n_resamples=n_resamples,
                     seed=seed, method=method, paired=False,
                     point=float(statistic(arr)))


def paired_ratio_interval(baseline, treatment, statistic: Statistic = cvar_at, *,
                          level: float = DEFAULT_LEVEL,
                          n_resamples: int = DEFAULT_RESAMPLES,
                          seed: int = BOOTSTRAP_SEED,
                          method: str = "BCa",
                          paired: bool = True) -> TailEstimate:
    """Interval for `statistic(treatment) / statistic(baseline)`.

    With `paired=True` a single index vector is applied to both arms, which is
    correct whenever the arms share common random numbers. `paired=False` is
    kept so a test can show the difference rather than assert it.
    """
    a = np.asarray(baseline, dtype=float)
    b = np.asarray(treatment, dtype=float)
    if paired and a.shape != b.shape:
        raise ValueError("paired resampling needs two arms of the same length")

    def ratio(x, y):
        denominator = statistic(x)
        return float(statistic(y) / denominator) if denominator else float("nan")

    point = ratio(a, b)
    if paired:
        return _interval((a, b), ratio, level=level, n_resamples=n_resamples,
                         seed=seed, method=method, paired=True, point=point)

    # Unpaired: resample each arm independently, then take the ratio.
    rng = np.random.default_rng(seed)
    draws = np.array([
        ratio(rng.choice(a, size=a.size, replace=True),
              rng.choice(b, size=b.size, replace=True))
        for _ in range(n_resamples)
    ])
    tail = (1.0 - level) / 2.0
    low, high = np.percentile(draws[np.isfinite(draws)], [100 * tail, 100 * (1 - tail)])
    return TailEstimate(point=point, low=min(float(low), point),
                        high=max(float(high), point), method="percentile-unpaired",
                        n_resamples=n_resamples, seed=seed, level=level)


def ensemble_interval(values, *, level: float = DEFAULT_LEVEL,
                      seeds: tuple[int, ...] = ()) -> TailEstimate:
    """Interval from repeating the whole simulation, not from resampling one run.

    A bootstrap resamples inside a single draw, so it reports the sampling error
    of a statistic *given that draw*. When the simulation redraws its own
    randomness for each seed, some of the variation never appears in any one
    draw, and no amount of resampling recovers it. `water_vlan` showed the cost:
    the paired bootstrap interval held 26 of 40 simulation seeds where a 95%
    interval should hold about 38.

    So this takes the statistic computed at many seeds and reports where they
    fall. It is a prediction interval, not a confidence interval -- the width
    does not shrink with more seeds, because the question is "what would another
    run give?" rather than "where is the true mean?". That is the question a
    reader of a published figure is actually asking.

    The point estimate is the median rather than one nominated seed, so no
    single arbitrary draw sets the headline.

    Pass `seeds` for anything published. It is what makes the interval
    reproducible, and it is what the refusal below names when a run degenerates.
    """
    data = np.asarray(list(values), dtype=float)

    # Refuse rather than filter. `multiplier_at_seed` returns nan when the
    # baseline CVaR is zero, and dropping those quietly would publish an
    # interval built from whichever seeds happened to survive, with the count
    # as the only clue. A degenerate run is a result, not a rounding error.
    bad = ~np.isfinite(data)
    if bad.any():
        where = (", ".join(str(seeds[i]) for i in np.flatnonzero(bad))
                 if len(seeds) == data.size
                 else ", ".join(f"index {i}" for i in np.flatnonzero(bad)))
        raise ValueError(
            f"{int(bad.sum())} of {data.size} ensemble values are nan or inf, "
            f"at seeds: {where}. An interval over the rest would describe a "
            f"different experiment, so this refuses instead of filtering.")

    if data.size < 3:
        raise ValueError(
            f"an ensemble interval needs at least 3 values, got {data.size}")

    if seeds and len(seeds) != data.size:
        raise ValueError(
            f"{len(seeds)} seeds against {data.size} values -- the record would "
            f"not reproduce the interval")

    tail = (1.0 - level) / 2.0
    low, high = np.percentile(data, [100 * tail, 100 * (1 - tail)])
    return TailEstimate(point=float(np.median(data)), low=float(low), high=float(high),
                        method="ensemble", n_resamples=int(data.size),
                        seed=None, level=level, seeds=tuple(seeds))


# ------------------------------------------------- self-test


def _check(label: str, ok: bool, detail: str = "") -> bool:
    print(f"  {'PASS' if ok else 'FAIL'}  {label}{f' -- {detail}' if detail else ''}")
    return ok


def self_test() -> int:
    """Prove the estimators can report a wrong result. Returns 0 when sound."""
    import math

    print("tail_risk self-test")
    ok = True
    exp_var = -math.log(0.05)
    exp_cvar = exp_var + 1.0

    draws = np.random.default_rng(0).exponential(size=100_000)
    ok &= _check("exponential VaR matches the closed form",
                 abs(var_at(draws) - exp_var) < 0.05,
                 f"{var_at(draws):.4f} vs {exp_var:.4f}")
    ok &= _check("exponential CVaR matches the closed form",
                 abs(cvar_at(draws) - exp_cvar) < 0.05,
                 f"{cvar_at(draws):.4f} vs {exp_cvar:.4f}")

    # BCa runs a jackknife, so its cost grows with the sample rather than with
    # the resample count. Keep the self-test sample small and the published
    # runs at full size.
    est = tail_interval(draws[:4_000], cvar_at, n_resamples=400, seed=1)
    ok &= _check("the interval contains the closed-form answer",
                 est.low <= exp_cvar <= est.high, str(est))
    ok &= _check("the interval contains its own point estimate",
                 est.low <= est.point <= est.high, str(est))

    # The falsification. A correct estimator must beat the wrong one.
    def coverage(fn, replicates=40, size=1_200):
        hits = 0
        for r in range(replicates):
            sample = np.random.default_rng(500 + r).exponential(size=size)
            got = fn(sample, cvar_at, n_resamples=200, seed=r)
            hits += int(got.low <= exp_cvar <= got.high)
        return hits / replicates

    right, wrong = coverage(tail_interval), coverage(tail_only_interval)
    ok &= _check("the tail-only estimator under-covers, so the test can fail",
                 wrong < right, f"correct {right:.3f} vs tail-only {wrong:.3f}")

    base = np.random.default_rng(2).exponential(size=5_000)
    scaled = paired_ratio_interval(base, 1.1 * base, cvar_at,
                                   n_resamples=200, seed=3)
    ok &= _check("a paired scaled copy returns the exact scale factor",
                 abs(scaled.point - 1.1) < 1e-9 and scaled.half_width < 1e-6,
                 str(scaled))

    print("PASS" if ok else "FAIL")
    return 0 if ok else 1


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--self-test", action="store_true",
                    help="prove the estimators can report a wrong result")
    args = ap.parse_args(argv)
    if args.self_test:
        return self_test()
    ap.print_help()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
