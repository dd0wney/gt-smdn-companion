/-
  GTSMDN.Graph.CutEdge
  Cut edges, per-pair betweenness maximality, and protection-weighted criticality

  A *cut edge* for an ordered pair `(s, t)` is one that every shortest `s → t`
  path must traverse. Such an edge carries the entire shortest-path flow of that
  pair — its pair-level edge dependency is `1`, the maximum — so it is at least
  as "between" `s` and `t` as any vertex. This is the universal mechanism behind
  the book's Corollary B.1.2f ("edge BC dominates node BC"): the corollary's
  *whole-graph* form is only existentially true (a peripheral cut edge can lose
  to a central node after normalization — see `GTSMDN.BetweennessCentrality`),
  but the per-pair maximality below is a theorem for every graph.

  This module also adds the book's protection-weighted criticality (the
  `Φ^node + Φ^edge` of the GT-RQ denominator, Appendix B) as a multiplier on the
  structural betweenness. Protection lowers ease-of-compromise: a less-protected
  edge (larger traversal weight `w`) or a less-protected node — one *without* EDR,
  or a person who has *not* spotted the deception — carries a larger weight and is
  more critical. Weight enters as an explicit argument here — `FinDigraph` and the
  verified BC stack are untouched.
-/

import GTSMDN.Graph.Betweenness

open GTSMDN
namespace GTSMDN.FinDigraph

variable {n : ℕ} (g : FinDigraph n)

/-! ### Cut edges and per-pair maximality -/

/-- `e` is a *cut* for the ordered pair `(s, t)`: `t` is reachable from `s` and
every shortest `s → t` path traverses `e`. -/
def IsCutFor (e : Fin n × Fin n) (s t : Fin n) : Prop :=
  0 < g.sigma s t ∧ g.sigmaEdge s t e = g.sigma s t

/-- A cut edge carries the entire shortest-path flow of its pair: its edge
dependency is `1`, the per-pair maximum. -/
theorem edgeDep_eq_one_of_cut {e : Fin n × Fin n} {s t : Fin n}
    (h : g.IsCutFor e s t) : g.edgeDep s t e = 1 := by
  unfold edgeDep
  rw [h.2]
  unfold natRatio
  rw [if_neg (by have h1 := h.1; omega)]
  exact div_self (by exact_mod_cast h.1.ne')

/-- **Per-pair cut maximality** — the universal mechanism behind Cor. B.1.2f:
a cut edge for `(s, t)` is at least as between `s` and `t` as any vertex `v`. -/
theorem cut_dominates_node_pairwise {e : Fin n × Fin n} {s t : Fin n}
    (h : g.IsCutFor e s t) (v : Fin n) :
    g.pairDep s t v ≤ g.edgeDep s t e := by
  rw [g.edgeDep_eq_one_of_cut h]
  exact g.pairDep_le_one s t v

/-! ### Protection-weighted edge criticality (book Φ^edge) -/

/-- Weighted edge criticality: structural edge betweenness scaled by the
ease-of-traversal weight `w` (less protected ⇒ larger `w`). The book's Φ^edge
summand `BC(e)·w(e)`. -/
def weightedEdgeCrit (e : Fin n × Fin n) (w : ℚ) : ℚ := g.ebcNorm e * w

/-- The book's Φ^edge aggregate: total weighted criticality over an edge set. -/
def phiEdge (E : Finset (Fin n × Fin n)) (w : (Fin n × Fin n) → ℚ) : ℚ :=
  ∑ e ∈ E, g.weightedEdgeCrit e (w e)

/-- Less protection ⇒ higher criticality: weighted criticality is monotone in
the traversal weight (because structural BC is nonnegative). -/
theorem weightedEdgeCrit_mono (e : Fin n × Fin n) {w₁ w₂ : ℚ} (h : w₁ ≤ w₂) :
    g.weightedEdgeCrit e w₁ ≤ g.weightedEdgeCrit e w₂ := by
  unfold weightedEdgeCrit
  exact mul_le_mul_of_nonneg_left h (g.ebcNorm_nonneg e)

/-- Φ^edge is nonnegative when all weights are. -/
theorem phiEdge_nonneg (E : Finset (Fin n × Fin n)) (w : (Fin n × Fin n) → ℚ)
    (hw : ∀ e, 0 ≤ w e) : 0 ≤ g.phiEdge E w := by
  unfold phiEdge weightedEdgeCrit
  exact Finset.sum_nonneg fun e _ => mul_nonneg (g.ebcNorm_nonneg e) (hw e)

/-! ### Protection-weighted node criticality (book Φ^node)

Nodes carry protection too: a node with EDR — or a person who realises they are
being deceived — is harder to compromise, so it carries a *smaller*
ease-of-compromise weight, exactly as a well-protected edge does. Symmetric to
the edge case via `bcNorm`/`bcNorm_nonneg`. -/

/-- Weighted node criticality: structural node betweenness scaled by the
ease-of-compromise weight `w` (less protected — e.g. no EDR — ⇒ larger `w`). -/
def weightedNodeCrit (v : Fin n) (w : ℚ) : ℚ := g.bcNorm v * w

/-- The book's Φ^node aggregate over a node set. -/
def phiNode (V : Finset (Fin n)) (w : Fin n → ℚ) : ℚ :=
  ∑ v ∈ V, g.weightedNodeCrit v (w v)

/-- Less protection (e.g. losing EDR) ⇒ higher criticality: monotone in the
node's ease-of-compromise weight. -/
theorem weightedNodeCrit_mono (v : Fin n) {w₁ w₂ : ℚ} (h : w₁ ≤ w₂) :
    g.weightedNodeCrit v w₁ ≤ g.weightedNodeCrit v w₂ := by
  unfold weightedNodeCrit
  exact mul_le_mul_of_nonneg_left h (g.bcNorm_nonneg v)

/-- Φ^node is nonnegative when all weights are. -/
theorem phiNode_nonneg (V : Finset (Fin n)) (w : Fin n → ℚ)
    (hw : ∀ v, 0 ≤ w v) : 0 ≤ g.phiNode V w := by
  unfold phiNode weightedNodeCrit
  exact Finset.sum_nonneg fun v _ => mul_nonneg (g.bcNorm_nonneg v) (hw v)

/-! ### Combined criticality (book `Φ^node + Φ^edge`) -/

/-- The total protection-weighted criticality entering the GT-RQ denominator:
`Φ^node + Φ^edge`. -/
def phiTotal (V : Finset (Fin n)) (E : Finset (Fin n × Fin n))
    (wN : Fin n → ℚ) (wE : (Fin n × Fin n) → ℚ) : ℚ :=
  g.phiNode V wN + g.phiEdge E wE

/-- The combined criticality is nonnegative when all weights are. -/
theorem phiTotal_nonneg (V : Finset (Fin n)) (E : Finset (Fin n × Fin n))
    (wN : Fin n → ℚ) (wE : (Fin n × Fin n) → ℚ)
    (hN : ∀ v, 0 ≤ wN v) (hE : ∀ e, 0 ≤ wE e) :
    0 ≤ g.phiTotal V E wN wE :=
  add_nonneg (g.phiNode_nonneg V wN hN) (g.phiEdge_nonneg E wE hE)

/-! ### A graph-grounded instance of the cut mechanism

The cut mechanism fires on a real `FinDigraph`, kernel-checked by `decide` —
grounding `cut_dominates_node_pairwise` in computed graph structure rather than
the asserted `BC` literals of `GTSMDN.BetweennessCentrality.edge_bc_dominance_example`. -/

/-- Directed path `0 → 1 → 2 → 3`. -/
def pathFix : FinDigraph 4 where
  adj := fun a b => [(0, 1), (1, 2), (2, 3)].contains (a.val, b.val)

/-- Edge `(1, 2)` is a cut for `(0, 3)`: the only shortest `0 → 3` path,
`[0, 1, 2, 3]`, must traverse it. -/
theorem pathFix_cut : pathFix.IsCutFor (1, 2) 0 3 := by
  unfold IsCutFor; exact ⟨by decide, by decide⟩

/-- On `pathFix`, the cut edge `(1, 2)` is at least as between `0` and `3` as any
vertex — a concrete, kernel-checked instance of `cut_dominates_node_pairwise`. -/
theorem pathFix_edge_dominates (v : Fin 4) :
    pathFix.pairDep 0 3 v ≤ pathFix.edgeDep 0 3 (1, 2) :=
  pathFix.cut_dominates_node_pairwise pathFix_cut v

end GTSMDN.FinDigraph
