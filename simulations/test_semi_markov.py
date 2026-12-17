"""Tests for the four-state semi-Markov simulator: simulation against exact formulas."""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).parent))

import numpy as np
import pytest

from semi_markov import (
    SemiMarkovParams,
    exact_mttf,
    exact_operational_share,
    failure_probability,
    gt_rq_to_secure_share,
    simulate_time_to_failure,
    simulate_operational_share,
)

SHAPES = [0.5, 1.0, 3.0]


def exponential_failure_cdf(p: SemiMarkovParams, t: float) -> float:
    """P(failed by t) for shape 1, from the Markov generator, independent of the simulator."""
    a, e = p.p_recover_from_degraded, p.p_fail_from_compromised
    rates = 1.0 / np.array(p.mean_dwell_days)
    jump = np.array([[0, 1, 0], [a, 0, 1 - a], [0, 1 - e, 0]])
    generator = rates[:, None] * (jump - np.eye(3))
    vals, vecs = np.linalg.eig(generator)
    expm = (vecs * np.exp(vals * t)) @ np.linalg.inv(vecs)
    return 1.0 - float(np.real(expm[0].sum()))


@pytest.mark.parametrize("gt_rq,share", [(0.10, 1 / 11), (0.25, 0.2), (0.5, 1 / 3), (1.0, 0.5), (2.0, 2 / 3)])
def test_gt_rq_to_secure_share_at_band_edges(gt_rq, share):
    assert gt_rq_to_secure_share(gt_rq) == pytest.approx(share)


@pytest.mark.parametrize("bad", [0.0, -1.0, float("nan"), float("inf")])
def test_gt_rq_to_secure_share_rejects_invalid(bad):
    with pytest.raises(ValueError):
        gt_rq_to_secure_share(bad)


@pytest.mark.parametrize("shape", SHAPES)
def test_operational_share_depends_only_on_mean_dwell(shape):
    p = SemiMarkovParams(shape=shape)
    assert simulate_operational_share(p, n_iter=1_000, horizon_days=60_000) == pytest.approx(exact_operational_share(p), abs=0.01)


@pytest.mark.parametrize("shape", SHAPES)
def test_mttf_matches_exact_for_every_shape(shape):
    p = SemiMarkovParams(shape=shape)
    times = simulate_time_to_failure(p, n_iter=100_000)
    stderr = times.std() / np.sqrt(len(times))
    assert abs(times.mean() - exact_mttf(p)) < 4 * stderr


@pytest.mark.parametrize("days", [30, 90, 365, 1500])
def test_memoryless_case_matches_generator(days):
    p = SemiMarkovParams(shape=1.0)
    times = simulate_time_to_failure(p, n_iter=200_000)
    assert failure_probability(times, days) == pytest.approx(exponential_failure_cdf(p, days), abs=0.005)


def test_dwell_shape_changes_early_risk():
    early = [failure_probability(simulate_time_to_failure(SemiMarkovParams(shape=k)), 90) for k in SHAPES]
    assert early[0] > early[1] > early[2]


def test_reproducible():
    p = SemiMarkovParams()
    assert np.array_equal(simulate_time_to_failure(p, 1_000), simulate_time_to_failure(p, 1_000))


@pytest.mark.parametrize("kwargs", [
    {"mean_dwell_days": (0.0, 1.0, 1.0)},
    {"mean_dwell_days": (1.0, 1.0)},
    {"p_recover_from_degraded": 1.0},
    {"p_fail_from_compromised": 0.0},
    {"shape": 0.0},
])
def test_invalid_params_rejected(kwargs):
    with pytest.raises(ValueError):
        SemiMarkovParams(**kwargs)
