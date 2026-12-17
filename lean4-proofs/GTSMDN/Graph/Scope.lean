/-
  GTSMDN.Graph.Scope
  Where the informal betweenness claims hold, and where they fail

  `GTSMDN.BetweennessCentrality` carries three illustrative facts about asserted
  `BC` literals. This module replaces assertion with computation on small graphs
  and records the counterexamples that bound the general claims:

  * the n = 3 base case of B.3.2 holds on a computed graph, middle BC exactly 1;
  * adding a vertex can lower a critical node's BC below the critical threshold,
    so the hypothesis of `bc_preserves_criticality` is not automatic;
  * the best edge can lose to the best node after normalization, so the
    whole-graph form of Corollary B.1.2f is not a theorem.
-/

import GTSMDN.Graph.FastBC

set_option maxRecDepth 8192

open GTSMDN
namespace GTSMDN.FinDigraph

/-- Undirected path `A – B – C`, as symmetric directed edges. -/
def path3 : FinDigraph 3 where
  adj := fun a b => [(0, 1), (1, 0), (1, 2), (2, 1)].contains (a.val, b.val)

/-- **Base case of B.3.2, computed.** The middle of `A – B – C` has normalized
betweenness exactly `1`, the ends exactly `0`. -/
theorem path3_bc : path3.bcNorm 0 = 0 ∧ path3.bcNorm 1 = 1 ∧ path3.bcNorm 2 = 0 := by
  simp only [← bcNormFast_eq]
  decide +kernel

/-- `path3` with one extra, unconnected vertex. -/
def path3Plus : FinDigraph 4 where
  adj := fun a b => [(0, 1), (1, 0), (1, 2), (2, 1)].contains (a.val, b.val)

/-- **Growth can demote a critical node.** Adding one vertex takes `B` from `1`
to `1/3`, below the book's `0.75` threshold, although its own connections are
unchanged: normalization divides by the number of pairs. -/
theorem growth_can_demote :
    path3.bcNorm 1 = 1 ∧ path3Plus.bcNorm 1 = 1 / 3 := by
  refine ⟨path3_bc.2.1, ?_⟩
  rw [← bcNormFast_eq]
  decide +kernel

/-- Directed path on five vertices. -/
def path5 : FinDigraph 5 where
  adj := fun a b => decide (a.val + 1 = b.val)

/-- **Whole-graph edge dominance is not a theorem.** On `0 → 1 → 2 → 3 → 4`,
*every* edge has strictly smaller normalized betweenness than node `2`. (The
per-pair form, `cut_dominates_node_pairwise`, does hold on every graph.) -/
theorem node_can_dominate_every_edge :
    ∀ e : Fin 5 × Fin 5, path5.ebcNorm e < path5.bcNorm 2 := by
  intro e
  rw [← bcNormFast_eq, ← ebcNormFast_eq]
  revert e
  decide +kernel

/-- A single directed edge plus one isolated vertex, so that `n = 3` and both
normalizations are in their ordinary (non-degenerate) range. -/
def link : FinDigraph 3 where
  adj := fun a b => decide (a = 0 ∧ b = 1)

/-- **But an edge can dominate every node**, here on computed centralities rather
than asserted literals: a link between two systems has positive edge
betweenness while no vertex lies between anything. -/
theorem edge_can_dominate_every_node :
    ∀ v : Fin 3, link.bcNorm v < link.ebcNorm (0, 1) := by
  intro v
  rw [← bcNormFast_eq, ← ebcNormFast_eq]
  revert v
  decide +kernel

end GTSMDN.FinDigraph
