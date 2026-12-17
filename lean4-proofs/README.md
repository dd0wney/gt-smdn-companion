# GT-SMDN Formal Proofs in Lean 4

[![Lean 4](https://img.shields.io/badge/Lean-4.30.0-blue)](https://lean-lang.org/)
[![Mathlib4](https://img.shields.io/badge/mathlib4-latest-green)](https://github.com/leanprover-community/mathlib4)

Machine-checkable formal proofs for the **Game-Theoretic Semi-Markov Decision Network (GT-SMDN)** framework.

## Reference

These proofs formalize key theorems from:

> **Protecting Critical Infrastructure: A Game-Theoretic Approach to Security Modelling and Decision Networks**
> Darragh Downey, 2025
> ISBN: 978-1-7642466-0-6

## Formalized Theorems

### GT-RQ Metric (GTSMDN.GTRQ)

| Theorem | Statement | Status |
|---------|-----------|--------|
| **B.6.2** | GT-RQ bounds: `0 < GT-RQ < ∞` | ✓ Proven |
| **B.6.3** | Entropy floor prevents singularity | ✓ Proven |
| **B.7.1a** | Edge-aware GT-RQ ≤ node-only, strict iff `BC_edge > 0` (`node_gt_edge_iff`) | ✓ Proven |
| **γ₀ units** | GT-RQ is invariant when `μ`, `λ`, `γ₀` rescale together, and inflates if `γ₀` is left behind | ✓ Proven |
| **GT-AA** | Exact reciprocal; dropping `E` is a strict lower bound (`entropy_free_lt_GT_AA`) | ✓ Proven |
| **Weighted form** | Positive, finite, antitone in `Φ`; recovers the edge-aware form on a real graph | ✓ Proven |

### Entropy (GTSMDN.Entropy)

| Theorem | Statement | Status |
|---------|-----------|--------|
| **Axiom B.7.1b** | Entropy bounds: `E_MIN ≤ E ≤ E_MAX` | ✓ Proven |
| **B.7.6a** | Single vulnerability: clamped weighted score; equals `E_max` at full weight | ✓ Proven |
| **B.7.6b** | Maximum dominance, with equality case; no floor hypothesis once both sides are clamped (`avgEntropy_le_maxEntropy`) | ✓ Proven |
| **B.7.5a** | Exact, additive entropy change under fixed `N` (`rawAfter_eq`, `patch_delta_exact`) | ✓ Proven |

### Betweenness Centrality (GTSMDN.BetweennessCentrality)

| Theorem | Statement | Status |
|---------|-----------|--------|
| **B.2.2** | BC-Risk correspondence | ✓ Proven |
| **B.3.2** | BC identifies critical nodes (base case) | ✓ Proven |
| **B.1.2f** | Per pair, a cut edge dominates every node; whole-graph, either can win (`Graph.Scope`) | ✓ Proven / counterexample |
| **B.3.6** | Ignoring BC leads to absurd decisions | ✓ Witness |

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
| **Only means matter** | The renewal-reward odds are mean secure time over mean vulnerable time | ✓ Proven |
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

- **Structural proofs**: Core theorems like GT-RQ boundedness (B.6.2) and
  edge inclusion necessity (B.7.1a) are proven from first principles using
  algebraic manipulation of the definitions.

- **Constructive witnesses**: Some existence claims (e.g., edge BC dominance)
  are demonstrated via concrete numerical examples from the book's case studies.
  These prove the phenomenon is possible, with the general argument given in
  the book text.

- **No axioms**: B.7.6b was once an axiom, and an unsound one. It is now
  proven, and `make lean-audit` checks every module in the source tree.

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
│   └── PriorityFlow.lean  # Priority Flow theorem (D.2.1)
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
  isbn      = {978-1-7642466-0-6}
}

@software{gtsmdn_proofs,
  title     = {GT-SMDN Formal Proofs in Lean 4},
  author    = {Downey, Darragh},
  year      = {2025},
  url       = {https://github.com/dd0wney/gt-smdn-companion}
}
```

## License

MIT License - See [LICENSE](LICENSE) for details.

## Contributing

Contributions welcome! Particularly:
- Adding proofs for additional theorems from Appendix B
- Improving proof efficiency
- Adding documentation

Please open an issue first to discuss proposed changes.
