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

/-! ## Theorem B.2.2: BC-Risk Correspondence -/

/-- High BC nodes correspond to critical failure points.
    This is formalized as: BC(v) > threshold → v is critical
-/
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

/-! ## Corollary B.1.2f: Edge BC Dominates Node BC -/

/-- Constructive witness: edge BC can exceed node BC.
    Demonstrates with the "Steve scenario" from Chapter 5 where
    the knowledge edge has BC = 1.0 while Steve's node BC = 0.89.

    This is an existence proof — it shows the phenomenon is possible,
    not that it always occurs. The existential form is *correct by design*:
    whole-graph edge dominance is genuinely NOT universal, because edge BC
    normalizes by `n(n-1)` and node BC by `(n-1)(n-2)`. Both directions are
    kernel-checked on computed centralities in `GTSMDN.Graph.Scope`:
    `node_can_dominate_every_edge` (a 5-vertex path where every edge loses to
    the middle node) and `edge_can_dominate_every_node`.

    What *is* universal is the per-pair mechanism, now a machine-checked
    theorem `GTSMDN.FinDigraph.cut_dominates_node_pairwise`
    (`GTSMDN.Graph.CutEdge`): an edge every shortest `s → t` path must cross
    has `edgeDep s t e = 1`, the per-pair maximum, ≥ any vertex's `pairDep`.
    `GTSMDN.FinDigraph.pathFix_edge_dominates` grounds that mechanism in a
    concrete graph (kernel-checked), so the phenomenon below rests on computed
    structure, not only the asserted literals here. -/
theorem edge_bc_dominance_example :
    ∃ (bc_edge bc_node : BC), bc_edge.val > bc_node.val := by
  -- Constructive proof: Steve scenario where knowledge edge BC = 1.0, Steve BC = 0.89
  use ⟨1.0, by norm_num, by norm_num⟩
  use ⟨0.89, by norm_num, by norm_num⟩
  norm_num

/-! ## Theorem B.3.2: BC Identifies Critical Nodes at Any Scale (Induction) -/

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

/-- **If** a node's BC does not fall, it stays critical. The hypothesis
    `h_preserved` carries all the content and is *not* automatic as a network
    grows: `GTSMDN.FinDigraph.growth_can_demote` exhibits a node whose BC drops
    from `1` to `1/3` when one unrelated vertex is added. -/
theorem bc_preserves_criticality (bc_before bc_after : BC)
    (h_critical : bc_before.val > CRITICAL_THRESHOLD)
    (h_preserved : bc_after.val ≥ bc_before.val) :
    bc_after.val > CRITICAL_THRESHOLD := by
  linarith

/-! ## Theorem B.3.6: Ignoring BC Leads to Absurd Decisions -/

/-- Constructive demonstration: the ratio between Steve's BC (0.89)
    and an intern's BC (0.001) exceeds 100×, showing that treating
    all nodes equally ignores order-of-magnitude risk differences.

    This supports the reductio argument in Theorem B.3.6:
    if BC were irrelevant, protecting Steve and the intern would
    have equal priority — which contradicts operational reality. -/
theorem bc_ratio_demonstrates_significance :
    let steve_bc : BC := ⟨0.89, by norm_num, by norm_num⟩
    let intern_bc : BC := ⟨0.001, by norm_num, by norm_num⟩
    steve_bc.val / intern_bc.val > 100 := by
  simp only
  norm_num

end GTSMDN.BetweennessCentrality
