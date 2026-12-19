/-
  GTSMDN.BetweennessCentrality
  Betweenness centrality definitions and risk correspondence theorems
-/

import GTSMDN.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic

namespace GTSMDN.BetweennessCentrality

open GTSMDN

/-! ## Definition B.2.1: Betweenness Centrality -/

/-- Represents a node in the infrastructure graph -/
structure Node where
  id : ℕ

/-- Edge in infrastructure graph with type annotation -/
inductive EdgeType
  | credential   -- Authentication dependencies
  | knowledge    -- Information exclusivity
  | trust        -- Implicit authorization
  | physical     -- Spatial proximity
  | vendor       -- Third-party relationships
  | authority    -- Hierarchical permissions
  | procedural   -- Workflow dependencies
  | temporal     -- Time-based relationships
  | social       -- Interpersonal relationships

/-- Represents shortest path count information for BC calculation -/
structure PathInfo where
  source : Node
  target : Node
  total_paths : ℕ           -- σ_st: total shortest paths
  paths_through : ℕ         -- σ_st(v): paths through node v
  h_through_le : paths_through ≤ total_paths

/-- Raw (unnormalized) betweenness centrality
    BC(v) = Σ_{s≠v≠t} σ_st(v) / σ_st
-/
noncomputable def BC_raw (paths : List PathInfo) : ℝ :=
  paths.foldl (fun acc p =>
    if p.total_paths > 0 then
      acc + (p.paths_through : ℝ) / (p.total_paths : ℝ)
    else acc
  ) 0

/-- Normalized betweenness centrality in [0, 1]
    BC_norm(v) = 2 × BC(v) / ((n-1)(n-2))

    Note: this constructor accepts an arbitrary real `bc_raw`, so it clamps
    to [0,1] as type-level defense for non-graph inputs. For centralities
    actually computed from a graph the clamp is provably unnecessary:
    `GTSMDN.Graph.Betweenness` defines BC from shortest-path counts
    (σ_st(v)/σ_st) and proves `bcNorm_nonneg`/`bcNorm_le_one`, so
    `FinDigraph.bcOf` builds this `BC` type with no clamping at all. -/
noncomputable def BC_normalized (bc_raw : ℝ) (n : ℕ) : BC :=
  let normalization := 2 / ((n - 1 : ℝ) * (n - 2 : ℝ))
  let normalized := bc_raw * normalization
  ⟨max 0 (min normalized 1),
   le_max_left 0 _,
   max_le (by norm_num) (min_le_right _ 1)⟩

/-! ## Modelling Assumption B.2.2: BC and Risk

The book states this as an assumption, not a theorem: a node with high BC is a
good candidate for a critical failure point. Nothing here proves it. Lean can
check how BC is defined and computed; it cannot check whether a high score
means a real failure would be critical. -/

/-- The threshold reading of the assumption, as a definition: a node is called
    critical when its BC exceeds the threshold. -/
def is_critical (bc : BC) (threshold : ℝ) : Prop :=
  bc.val > threshold

/-- Critical threshold from empirical analysis -/
def CRITICAL_THRESHOLD : ℝ := 0.75

/-- Convenience lemma: unfolds the `is_critical` definition.
    The substantive claim is that BC > 0.75 empirically corresponds
    to critical failure points — that's an empirical observation
    from the case studies, not a mathematical theorem. -/
theorem high_bc_is_critical (bc : BC) (h : bc.val > CRITICAL_THRESHOLD) :
    is_critical bc CRITICAL_THRESHOLD :=
  h

/-! ## Remark B.1.2f: Edges and Nodes -/

/-- Existence only: some edge centrality exceeds some node centrality.

    The witness is the two-node graph `a → b`. Its one edge carries one of the
    two ordered pairs, so its normalised BC is `1/2`, and neither node lies
    between two others, so both score `0`. The statement is `∃` over two
    bounded reals and carries no more than that.

    It is *not* the Steve scenario. No graph gives an edge a normalised BC
    of `1.0`.
    A shortest path that uses `a → b` cannot start at `b` or end at `a`, so
    at most `(n-1)(n-2) + 1` of the `n(n-1)` ordered pairs can cross one edge,
    and the normalised value is strictly below 1 for every `n ≥ 2`. In all six
    published models the largest edge BC is below the largest node BC.

    Whole-graph edge dominance is genuinely not universal: edge BC normalises
    by `n(n-1)` and node BC by `(n-1)(n-2)`, so a peripheral cut edge loses to
    a central node (on the path `0-1-2-3-4-5-6`, edge `(0,1)` has normalised BC
    `12/42` while node `3` has `18/30`).

    What *is* universal is the per-pair mechanism, a machine-checked theorem:
    `GTSMDN.FinDigraph.cut_dominates_node_pairwise` (`GTSMDN.Graph.CutEdge`).
    An edge every shortest `s → t` path must cross has `edgeDep s t e = 1`,
    the per-pair maximum, at least any vertex's `pairDep`. That `1` is the
    number the book's "perfect bottleneck" is entitled to, and it is a
    statement about one pair, not about the graph.

    Both directions of whole-graph dominance are kernel-checked on computed
    centralities in `GTSMDN.Graph.Scope`: `node_can_dominate_every_edge` (a
    5-vertex path where every edge loses to the middle node) and
    `edge_can_dominate_every_node`. `GTSMDN.FinDigraph.pathFix_edge_dominates`
    grounds the per-pair mechanism in a concrete graph, so the phenomenon
    rests on computed structure, not only on the literals asserted here. -/
theorem edge_bc_dominance_example :
    ∃ (bc_edge bc_node : BC), bc_edge.val > bc_node.val := by
  use ⟨1 / 2, by norm_num, by norm_num⟩
  use ⟨0, le_refl _, zero_le_one⟩
  norm_num

/-! ## Structural Proposition B.3.2: BC Identifies Critical Nodes at Any Scale (base case only) -/

/-- Base case: for n=3 nodes in path A-B-C, the middle node has highest BC.

    This asserts the `BC` literals directly; `GTSMDN.FinDigraph.path3_bc` computes
    the same values (0, 1, 0) from the graph. The *general* mechanism is
    machine-checked over computed graphs in `GTSMDN.Graph.Terminal`:
    `bcNorm_eq_zero_of_no_in_edges`/`…_of_no_out_edges` prove a source/sink (hence
    any path endpoint) has betweenness exactly `0`, and `pathBC_middle_dominates`
    shows the middle strictly exceeds the ends on an actual `FinDigraph` — so the
    "middle > ends" claim no longer rests on asserted literals alone. -/
theorem bc_base_case_path :
    let bc_a : BC := ⟨0, by norm_num, by norm_num⟩
    let bc_b : BC := ⟨1, by norm_num, by norm_num⟩  -- Normalized for 3 nodes
    let bc_c : BC := ⟨0, by norm_num, by norm_num⟩
    bc_b.val > bc_a.val ∧ bc_b.val > bc_c.val := by
  simp only
  norm_num

/-- Transitivity of `>` through `≥`, and nothing more.

    This is not the inductive step of Structural Proposition B.3.2. `h_preserved` assumes the
    node's BC did not fall when the graph grew, which is the claim an induction
    would have to prove, and it is not automatic: normalised BC divides by
    `(n-1)(n-2)`, so adding a leaf elsewhere lowers it.
    `GTSMDN.FinDigraph.growth_can_demote` exhibits a node whose BC drops from
    `1` to `1/3` when one unrelated vertex is added. No induction over graph
    size exists in this library. -/
theorem bc_preserves_criticality (bc_before bc_after : BC)
    (h_critical : bc_before.val > CRITICAL_THRESHOLD)
    (h_preserved : bc_after.val ≥ bc_before.val) :
    bc_after.val > CRITICAL_THRESHOLD := by
  linarith

/-! ## Structural Proposition B.3.6: Ignoring BC Leads to Absurd Decisions -/

/-- Arithmetic: `0.89 / 0.001 > 100`.

    Both numbers are typed in, not computed from a graph, so this checks a
    division and is not a proof of Structural Proposition B.3.6. That proposition is an argument
    about priorities, not a mathematical statement, and it is not
    machine-checked. -/
theorem bc_ratio_demonstrates_significance :
    let steve_bc : BC := ⟨0.89, by norm_num, by norm_num⟩
    let intern_bc : BC := ⟨0.001, by norm_num, by norm_num⟩
    steve_bc.val / intern_bc.val > 100 := by
  simp only
  norm_num

end GTSMDN.BetweennessCentrality
