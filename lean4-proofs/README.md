# GT-SMDN Formal Proofs in Lean 4

[![Lean 4](https://img.shields.io/badge/Lean-4.30.0-blue)](https://lean-lang.org/)
[![Mathlib4](https://img.shields.io/badge/mathlib4-v4.30.0-green)](https://github.com/leanprover-community/mathlib4)

Machine-checkable formal proofs for the **Game-Theoretic Semi-Markov Decision Network (GT-SMDN)** framework.

## Reference

These proofs formalize key theorems from:

> **Protecting Critical Infrastructure: A Game-Theoretic Approach to Security Modelling and Decision Networks**
> Darragh Downey, 2025 (first edition)
> ISBN: 978-0-6467-2218-4 (ebook)
>
> The proofs match the ebook revision of December 2026, release tag `ebook-2026-12-19-r2`.

## Formalized Theorems

### GT-RQ Metric (GTSMDN.GTRQ)

| Theorem | Statement | Status |
|---------|-----------|--------|
| **B.6.2** (Theorem: GT-RQ Bounds) | Node form: `0 < μ/(λ(1+BC)+E) < μ/E` (`GT_RQ_bounded`); the weighted form is bounded the same way. The book's game-theoretic form with σ*, L and Ψ is not formalised | ✓ Proven (node and weighted forms) |
| **B.6.3** (Corollary: Entropy Floor) | Restates B.6.2: GT-RQ ≠ 0 and GT-RQ < μ/E (`entropy_prevents_singularity`). Here λ > 0 already keeps the denominator positive, so the book's case of a zero attack term under optimal defence is not modelled | ✓ Proven (restates B.6.2) |
| **B.7.1a** | Edge-aware GT-RQ ≤ node-only, strict iff `BC_edge > 0` (`node_gt_edge_iff`) | ✓ Proven |
| **γ₀ units** | GT-RQ is invariant when `μ`, `λ`, `γ₀` rescale together, and inflates if `μ` and `λ` move to a longer unit (`c > 1`) while `γ₀` stays fixed (`GT_RQ_master_inflates_of_fixed_gamma`) | ✓ Proven |
| **GT-AA** | Exact reciprocal; dropping `E` is a strict lower bound (`entropy_free_lt_GT_AA`) | ✓ Proven |
| **Weighted form** | Positive, finite, antitone in `Φ`; recovers the edge-aware form on a real graph | ✓ Proven |

### Entropy (GTSMDN.Entropy)

| Theorem | Statement | Status |
|---------|-----------|--------|
| **Axiom B.7.1b** | The clamped `E_avg` lies in `[E_MIN, E_MAX]` by construction (`E_avg_bounded`). The `Entropy` type that GT-RQ takes requires only `0 < E < 1` | By construction |
| **B.7.6a** | One vulnerability: `E_avg` is the clamped weighted score; the unclamped mean equals `E_max` at full weight (`single_vuln_equivalence`, `single_vuln_full_weight`). A CVSS 8 finding at weight 1/2 shows that they can differ (`single_vuln_weight_is_load_bearing`) | ✓ Proven, 1 counterexample |
| **B.7.6b** | Maximum dominance with equality case; no floor hypothesis once both sides are clamped (`rawAvg_le_E_max`, `avgEntropy_le_maxEntropy`). Still holds after any patch set (`rawAfter_le_E_max`). The book's clamped-vs-unclamped form needs the floor (`E_max_ge_E_avg`) | ✓ Proven, 1 counterexample |
| **B.7.5a** | Exact, additive entropy change under fixed `N` (`rawAfter_eq`, `patch_delta_exact`). Patching never raises entropy (`patch_never_raises`). Under a renormalised `N−1` it can (`renormalising_can_raise_entropy`) | ✓ Proven |
| **B.7.4d** | Adding a CVE to the tracked set lowers the unclamped average exactly when its weighted score is below the mean weighted score `10·rawAvg`, and leaves it unchanged at equality (`rawAvg_insert`, `rawAvg_insert_lt_iff`, `rawAvg_insert_eq_iff`). No `N > 0` hypothesis | ✓ Proven, 3 counterexamples |
| **B.7.4e patching** | `E_max` is the maximum over the unpatched tracked CVEs, and is 0 when every tracked CVE is patched (`E_max_of_all_patched`). A patch never raises it (`E_max_antitone`, `E_max_patch_le`). Patching CVE `j` lowers it exactly when `j` is tracked, unpatched, scores above 0, and every other unpatched CVE scores strictly below it (`E_max_patch_lt_iff`) | ✓ Proven, 4 counterexamples |
| **B.7.4d/e limits** | `E_max = 1` exactly when an unpatched tracked CVE scores CVSS 10.0 (`E_max_eq_one_iff`). Counting by score instead of by CVE identifier can change the unclamped average: {8, 8, 2} gives 0.6, and merging the two 8s gives 0.5 (`duplicate_scores_counted`, `merging_duplicate_rows_lowers_entropy`) | ✓ Proven |

### Portfolio entropy (GTSMDN.PortfolioScope)

| Theorem | Statement | Status |
|---------|-----------|--------|
| **B.7.5g/h** | A patch can lower the Process Score: three Critical and one Low give `binEntropy (3/4)`; patch one Critical to "none known" and two Critical and one Low give `binEntropy (2/3)`, which is larger (`patch_can_lower_process_score`). With no scored system, the score is 100 (`processScore_of_none_scored`) | ✓ Counterexample |

### Betweenness Centrality (GTSMDN.BetweennessCentrality)

| Theorem | Statement | Status |
|---------|-----------|--------|
| **B.2.2** (Modelling Assumption: BC and Risk) | Modelling assumption (BC and risk), not a theorem. `high_bc_is_critical` only unfolds the definition `is_critical` (BC above 0.75). Whether a high BC means a critical failure cannot be machine-checked | Definition, not a proof |
| **B.3.2** | Base case only: the middle of a 3-node path scores 1, the ends 0 (`path3_bc`, `pathBC_middle_dominates`). No induction exists: `bc_preserves_criticality` is transitivity, and `growth_can_demote` shows BC can fall as the graph grows | ✓ Proven (base case only) |
| **B.1.2f** | Per pair, a cut edge dominates every node (`cut_dominates_node_pairwise`); whole-graph, either can win (`Graph.Scope`) | ✓ Proven / counterexample |
| **B.3.6** | `0.89 / 0.001 > 100` on typed-in literals | Arithmetic, not a proof of B.3.6 |

### Patching (GTSMDN.Patching)

| Theorem | Statement | Status |
|---------|-----------|--------|
| **B.7.5b** | Closed-form gain `μδ/((C+E)(C+E−δ))` (`patch_gain_closed_form`) | ✓ Proven |
| **B.7.5c** | At equal cost, patching the top `k` by `CVSS × w` is optimal (`top_k_patches_optimal`) | ✓ Proven |
| — | At unequal cost, best-ratio-first can lose (`greedy_by_ratio_not_optimal`) | ✓ Counterexample |
| — | Bundled patches beat the sum of isolated gains (`patch_gain_superadditive`) | ✓ Proven |

### Semi-Markov (GTSMDN.SemiMarkov)

Under a stated two-state Secure/Vulnerable model. The time-average limit is cited (Howard 1971), not proven.

| Theorem | Statement | Status |
|---------|-----------|--------|
| **Odds of being secure** | `GT-RQ = A/(1−A)`, `A = GT-RQ/(1+GT-RQ)`, `GT-AA = (1−A)/A` | ✓ Proven |
| **Mean-ratio form** | The renewal-reward odds are mean secure time over mean vulnerable time (`odds_eq_mean_ratio`). `Sojourn` stores only a mean, so independence from the dwell-time distribution is assumed, not proven | ✓ Proven (algebra) |
| **Four-state odds** | `a·m_O / (m_D + b·m_C)` (`fourState_odds`) | ✓ Proven |
| **Mean time to failure** | The first-passage equations have exactly one solution (`mttf_unique`) | ✓ Proven |

### Priority Flow (GTSMDN.PriorityFlow)

| Theorem | Statement | Status |
|---------|-----------|--------|
| **D.2.1 (security)** | `no_upstream`: no propagation path from lower- to strictly higher-priority systems | ✓ Proven |
| **D.2.1 (DAG)** | `reaches_antisymm` / `flow_acyclic`: reachability over permitted flows is a partial order (no cycles) | ✓ Proven |
| — | `priority_antitone`: priority never increases along any propagation path | ✓ Proven |
| **σ = 0, BC(e) = 0** | On computed graphs: if every edge runs strictly downhill in priority, no shortest path runs upstream, and an upstream or equal-priority pair has `BC(e) = 0` because it is not an edge (`Graph.Upstream`) | ✓ Proven |

### Proof Methodology Notes

The formalization uses several proof techniques:

- **Structural proofs**: Core theorems like GT-RQ boundedness (B.6.2, node
  form) and edge inclusion necessity (B.7.1a) are proven by algebra on the
  definitions. B.6.2 and the semi-Markov results build on the `Euclid`
  library in this repository.

- **Constructive witnesses**: Some existence results use one small example
  graph or typed-in values, not the book's case studies. For example,
  `edge_can_dominate_every_node` uses a 3-vertex graph with one edge. An
  example shows only that a case can occur: the whole-graph form of Remark
  B.1.2f is not a theorem (`node_can_dominate_every_edge`).

- **No custom axioms**: proofs use only `propext`, `Classical.choice` and
  `Quot.sound`. B.7.6b is proven as a theorem. The `make lean-audit` target
  checks every GTSMDN module.

All proofs compile without errors via `lake build`. No `sorry` keywords remain.

## Building

### Prerequisites

- [Lean 4](https://lean-lang.org/lean4/doc/setup.html) (v4.30.0)
- [elan](https://github.com/leanprover/elan) (recommended)

### Build Commands

```bash
# Clone the repository
git clone https://github.com/dd0wney/gt-smdn-companion.git
cd gt-smdn-companion/lean4-proofs

# Fetch mathlib cache (significantly speeds up build)
lake exe cache get

# Build all proofs
lake build
```

### Verify Proofs

```bash
# Check all proofs compile without errors
lake build GTSMDN

# Run individual module checks
lake build GTSMDN.GTRQ
lake build GTSMDN.Entropy
lake build GTSMDN.BetweennessCentrality
lake build GTSMDN.Patching
```

## Project Structure

```
lean4-proofs/
├── lakefile.lean          # Lake project configuration
├── lean-toolchain         # Lean version specification
├── GTSMDN.lean            # Main library entry point
├── GTSMDN/
│   ├── Basic.lean         # Core types and definitions
│   ├── Entropy.lean       # Entropy theorems (B.7.x)
│   ├── GTRQ.lean          # GT-RQ metric theorems (B.6.x)
│   ├── BetweennessCentrality.lean  # BC theorems (B.2.x, B.3.x)
│   ├── Patching.lean      # Patching effectiveness (B.7.5x)
│   ├── SemiMarkov.lean    # GT-RQ as odds of being secure; four-state process
│   ├── PriorityFlow.lean  # Priority Flow theorem (D.2.1)
│   ├── PriorityFlowChecker.lean  # Certified checker for D.2.1 on an architecture export
│   ├── PortfolioScope.lean       # A patch can lower the Process Score (B.7.5g/h)
│   ├── Inhabited.lean     # Witnesses: the hypotheses can all hold together
│   ├── Necessity.lean     # Counterexamples: each hypothesis is load-bearing
│   └── Graph/             # BC over finite directed graphs, from first principles
│       ├── Basic.lean, Walks.lean, Split.lean, BFS.lean   # graphs, walks, shortest distance
│       ├── PathCount.lean, Recurrence.lean, Dependency.lean  # σ_st and its recurrence
│       ├── Betweenness.lean   # BC as the sum of σ_st(v)/σ_st, bounded in [0, 1]
│       ├── Brandes.lean, BrandesFast.lean, FastBC.lean  # fast BC, proven equal to the definition
│       ├── Fixtures.lean      # reference graphs with kernel-checked BC values
│       ├── Terminal.lean      # a source or sink has BC 0
│       ├── CutEdge.lean       # per-pair cut-edge dominance (Remark B.1.2f)
│       ├── Scope.lean         # where the informal BC claims hold and where they fail
│       └── Upstream.lean      # Priority Flow on computed graphs: σ = 0, BC(e) = 0
└── README.md
```

## Key Definitions

### GT-RQ (Game-Theoretic Resilience Quotient)

```lean
noncomputable def GT_RQ_node (μ : RecoveryRate) (cr : CompromiseRate) (bc_max : BC) (E : Entropy) : ℝ :=
  μ.val / (cr.val * (1 + bc_max.val) + E.val)
```

### System Entropy

```lean
structure Entropy where
  val : ℝ
  pos : 0 < val        -- E > 0 (Axiom: Non-Zero Entropy)
  bounded : val < 1    -- E < 1 for practical systems
```

### Betweenness Centrality

```lean
structure BC where
  val : ℝ
  nonneg : 0 ≤ val
  bounded : val ≤ 1
```

## Citation

If you use these proofs in academic work, please cite:

```bibtex
@book{downey2025gtsmdn,
  title     = {Protecting Critical Infrastructure: A Game-Theoretic Approach
               to Security Modelling and Decision Networks},
  author    = {Downey, Darragh},
  year      = {2025},
  isbn      = {978-0-6467-2218-4},
  note      = {Ebook revision of December 2026, release tag ebook-2026-12-19-r2}
}

@software{gtsmdn_proofs,
  title     = {GT-SMDN Formal Proofs in Lean 4},
  author    = {Downey, Darragh},
  year      = {2026},
  version   = {ebook-2026-12-19-r2},
  url       = {https://github.com/dd0wney/gt-smdn-companion}
}
```

## License

MIT License - See [LICENSE](LICENSE) for details.

## Contributing

This repository is generated from the book's source, so pull requests cannot be merged directly. Issues are welcome, and accepted fixes appear in the next generated release.
