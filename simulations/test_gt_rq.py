"""Tests for gt_rq.py — canonical GT-RQ formula, entropy sign, bootstrap CIs.

Canonical operational form (Chapter 2 bridge, Appendix B):
  GT-RQ = (D × R) / [(A × V × I)(1 + BC_target) + E_topo]
where E_topo = clip(1 − H_norm(BC), 0.01, 0.99) is topological concentration
(high = single-point-of-failure, matching Entropy.lean's "higher E = worse").
"""

from dataclasses import asdict

import numpy as np
import pytest

from simulations.gt_rq import (
    E_MAX,
    E_MIN,
    GTRQParams,
    bootstrap_risk_ci,
    shannon_dispersion,
    simulate_gt_rq,
    topological_entropy,
)

FLAT = [0.2] * 10                 # every node equally central
STAR = [1.0] + [0.0] * 9          # one node carries all shortest paths
SKEWED = [0.9, 0.05, 0.05] + [0.0] * 7


class TestTopologicalEntropy:
    def test_flat_distribution_is_least_fragile(self):
        assert topological_entropy(FLAT) == pytest.approx(E_MIN)

    def test_single_chokepoint_is_most_fragile(self):
        assert topological_entropy(STAR) == pytest.approx(E_MAX)

    def test_zero_bc_defaults_to_floor(self):
        assert topological_entropy([0.0, 0.0, 0.0]) == pytest.approx(E_MIN)

    def test_single_node_defaults_to_floor(self):
        assert topological_entropy([0.5]) == pytest.approx(E_MIN)

    def test_concentration_raises_entropy(self):
        assert topological_entropy(FLAT) < topological_entropy(SKEWED) < topological_entropy(STAR)

    def test_bounded(self):
        for bc in (FLAT, STAR, SKEWED, [0.3, 0.1, 0.0]):
            assert E_MIN <= topological_entropy(bc) <= E_MAX

    def test_shannon_dispersion_is_complement_before_clipping(self):
        # H_norm for SKEWED is interior, so no clipping: E_topo = 1 − H_norm
        h = shannon_dispersion(SKEWED) / np.log(len(SKEWED))
        assert topological_entropy(SKEWED) == pytest.approx(1.0 - h)


class TestEntropySign:
    """Regression for the sign inversion: brittle networks must score worse."""

    def test_chokepoint_scores_worse_than_diffuse_at_equal_mean_bc(self):
        # Equal mean BC (0.1) → identical random-mode bc_factor and RNG draws;
        # the only difference is concentration, so E_topo alone decides.
        diffuse = [0.1] * 10
        chokepoint = [1.0] + [0.0] * 9
        a = simulate_gt_rq(diffuse, adversarial=False, n_iter=5_000)
        b = simulate_gt_rq(chokepoint, adversarial=False, n_iter=5_000)
        assert a.bc_factor == pytest.approx(b.bc_factor)
        assert b.topological_entropy > a.topological_entropy
        assert b.gt_rq_mean < a.gt_rq_mean
        assert b.risk_cvar95 > a.risk_cvar95

    def test_network_entropy_field_keeps_shannon_meaning(self):
        """Back-compat: figures/reports read network_entropy as Shannon H."""
        r = simulate_gt_rq(SKEWED, adversarial=False, n_iter=100)
        assert r.network_entropy == pytest.approx(shannon_dispersion(SKEWED))


class TestBCCoupling:
    def test_adversarial_uses_max_bc(self):
        r = simulate_gt_rq(SKEWED, adversarial=True, n_iter=100)
        assert r.bc_factor == pytest.approx(1.0 + max(SKEWED))

    def test_random_uses_mean_bc(self):
        r = simulate_gt_rq(SKEWED, adversarial=False, n_iter=100)
        assert r.bc_factor == pytest.approx(1.0 + float(np.mean(SKEWED)))

    def test_formula_matches_canonical(self):
        """Recompute the canonical expression from the same RNG stream."""
        n = 1_000
        r = simulate_gt_rq(SKEWED, adversarial=False, n_iter=n, seed=7)
        rng = np.random.default_rng(7)
        p = GTRQParams()
        D = rng.beta(p.d_alpha, p.d_beta, size=n)
        R = rng.beta(p.r_alpha, p.r_beta, size=n)
        A = rng.gamma(shape=p.a_shape, scale=p.a_scale, size=n)
        V = rng.beta(p.v_alpha, p.v_beta, size=n)
        I = rng.beta(p.i_alpha, p.i_beta, size=n)
        expected = (D * R) / ((A * V * I) * (1 + np.mean(SKEWED)) + topological_entropy(SKEWED))
        assert r.gt_rq_mean == pytest.approx(float(np.mean(expected)))


class TestTargetingCountedOnce:
    """Adversarial targeting enters only through (1 + BC_max): no V/I boost."""

    def test_adversarial_formula_matches_canonical(self):
        n = 1_000
        r = simulate_gt_rq(SKEWED, adversarial=True, n_iter=n, seed=7)
        rng = np.random.default_rng(7)
        p = GTRQParams()
        D = rng.beta(p.d_alpha, p.d_beta, size=n)
        R = rng.beta(p.r_alpha, p.r_beta, size=n)
        A = rng.gamma(shape=p.a_shape, scale=p.a_scale, size=n)
        V = rng.beta(p.v_alpha, p.v_beta, size=n)
        I = rng.beta(p.i_alpha, p.i_beta, size=n)
        expected = (D * R) / ((A * V * I) * (1 + max(SKEWED)) + topological_entropy(SKEWED))
        assert r.gt_rq_mean == pytest.approx(float(np.mean(expected)))

    def test_boost_removed(self):
        import simulations.gt_rq as g
        assert not hasattr(g, "_adversarial_impact_boost")

    def test_flat_graph_has_no_adversarial_penalty(self):
        """With every node equally central there is no chokepoint to target."""
        a = simulate_gt_rq(FLAT, adversarial=False, n_iter=2_000)
        b = simulate_gt_rq(FLAT, adversarial=True, n_iter=2_000)
        assert a.gt_rq_mean == pytest.approx(b.gt_rq_mean)


class TestDeterminism:
    def test_same_seed_same_result(self):
        a = simulate_gt_rq(SKEWED, adversarial=True, n_iter=2_000, seed=42, n_boot=50)
        b = simulate_gt_rq(SKEWED, adversarial=True, n_iter=2_000, seed=42, n_boot=50)
        assert a == b

    def test_bootstrap_does_not_perturb_point_estimates(self):
        """CIs draw from an independent stream, so enabling them is side-effect free."""
        a = simulate_gt_rq(SKEWED, adversarial=True, n_iter=2_000, n_boot=0)
        b = simulate_gt_rq(SKEWED, adversarial=True, n_iter=2_000, n_boot=50)
        assert (a.gt_rq_mean, a.risk_var95, a.risk_cvar95) == (
            b.gt_rq_mean, b.risk_var95, b.risk_cvar95)


class TestBootstrapCI:
    def test_ci_brackets_point_estimate(self):
        r = simulate_gt_rq(SKEWED, adversarial=True, n_iter=5_000, n_boot=200)
        lo, hi = r.risk_var95_ci
        assert lo <= r.risk_var95 <= hi
        lo, hi = r.risk_cvar95_ci
        assert lo <= r.risk_cvar95 <= hi

    def test_ci_absent_when_disabled(self):
        r = simulate_gt_rq(SKEWED, adversarial=True, n_iter=500, n_boot=0)
        assert r.risk_var95_ci is None and r.risk_cvar95_ci is None

    def test_known_distribution(self):
        """Uniform(0,1): VaR_95 ≈ 0.95, CVaR_95 ≈ 0.975; CIs must cover them."""
        risk = np.random.default_rng(0).uniform(0, 1, size=20_000)
        (v_lo, v_hi), (c_lo, c_hi) = bootstrap_risk_ci(risk, n_boot=500, seed=1)
        assert v_lo < 0.95 < v_hi
        assert c_lo < 0.975 < c_hi
        assert v_hi - v_lo < 0.02

    def test_ci_narrows_with_more_samples(self):
        rng = np.random.default_rng(3)
        small = rng.exponential(size=1_000)
        large = rng.exponential(size=50_000)
        (_, _), (c_lo_s, c_hi_s) = bootstrap_risk_ci(small, n_boot=300, seed=1)
        (_, _), (c_lo_l, c_hi_l) = bootstrap_risk_ci(large, n_boot=300, seed=1)
        assert (c_hi_l - c_lo_l) < (c_hi_s - c_lo_s)

    def test_rejects_bad_n_boot(self):
        with pytest.raises(ValueError):
            bootstrap_risk_ci(np.ones(10), n_boot=0)


class TestSingleSourceOfTruth:
    """scenarios.py and sensitivity.py must not re-implement the formula."""

    def test_scenarios_layer_delegates(self):
        from simulations.scenarios import _run_gt_rq_for_layer
        for adv in (False, True):
            a = _run_gt_rq_for_layer("m", None, SKEWED, adv, 1_000, 42)
            b = simulate_gt_rq(SKEWED, adversarial=adv, n_iter=1_000, seed=42, model_name="m")
            # scenarios imports `gt_rq` as a top-level module, so the result
            # classes differ by import path; compare field values.
            assert asdict(a) == asdict(b)

    def test_no_inline_formula_copies(self):
        import pathlib
        here = pathlib.Path(__file__).parent
        for mod in ("scenarios.py", "sensitivity.py"):
            src = (here / mod).read_text()
            assert "(D * R) /" not in src, f"{mod} duplicates the GT-RQ formula"
