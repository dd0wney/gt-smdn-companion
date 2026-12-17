"""Tests for metrics.py — HEMR horizon scaling."""

import pytest

from simulations.metrics import (
    HEMR_CHAOS_THRESHOLD,
    HEMR_DEFAULT_MONTHS,
    hemr_event_counts,
    single_event_exceeds_threshold,
)


def test_six_months_halves_expected_events():
    full = hemr_event_counts(months=12, n_iter=200_000, seed=42)
    half = hemr_event_counts(months=6, n_iter=200_000, seed=42)
    assert full.mean() == pytest.approx(5.0, rel=0.01)   # 2 + 2 + 1 per year
    assert half.mean() / full.mean() == pytest.approx(0.5, rel=0.02)


def test_zero_months_rejected():
    with pytest.raises(ValueError):
        hemr_event_counts(months=0, n_iter=10, seed=42)


def test_threshold_is_quarterly_by_default():
    """The 15% chaos threshold is calibrated per quarter (Chapter 12 example)."""
    assert HEMR_DEFAULT_MONTHS == 3


def test_small_denominator_flag():
    # One event / n staff * 100 > 15%  <=>  n < 100/15 ≈ 6.67
    assert single_event_exceeds_threshold(6)
    assert not single_event_exceeds_threshold(7)
    assert HEMR_CHAOS_THRESHOLD == 15.0
