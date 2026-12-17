/-
  GTSMDN.Graph.Terminal
  Terminal vertices (sources / sinks) have zero betweenness.

  A vertex with no in-edges (a graph *source*) can only ever be the first vertex
  of a walk; one with no out-edges (a *sink*) only the last. So neither lies
  *between* two other vertices on any shortest path, and its betweenness is
  exactly 0. Path endpoints are the special case — this generalizes the endpoint
  half of `GTSMDN.BetweennessCentrality.bc_base_case_path` (the n=3 path A–B–C)
  from an asserted-literal instance to a universal theorem.
-/
import GTSMDN.Graph.Betweenness
import GTSMDN.Graph.Recurrence
import GTSMDN.Graph.Split
import GTSMDN.Graph.Walks

namespace GTSMDN.FinDigraph

variable {n : ℕ} (g : FinDigraph n)

/-- Two vertices appearing consecutively in a walk are adjacent. -/
private theorem adj_of_consec {init l₂ : List (Fin n)} {u v : Fin n}
    (hw : g.isWalk (init ++ u :: v :: l₂) = true) : g.adj u v = true := by
  have hchain := (isWalk_iff_isChain.mp hw).2
  exact (List.isChain_cons_cons.mp (List.isChain_append.mp hchain).2.1).1

/-- A non-head vertex of a walk has a predecessor adjacent to it. -/
private theorem exists_pred_adj {p : List (Fin n)} {v s : Fin n}
    (hw : g.isWalk p = true) (hv : v ∈ p) (hhead : p.head? = some s) (hvs : v ≠ s) :
    ∃ u, g.adj u v = true := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hv
  by_cases hl1 : l₁ = []
  · subst hl1
    simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hhead
    exact absurd hhead hvs
  · refine ⟨l₁.getLast hl1, ?_⟩
    have hsplit : l₁ ++ v :: l₂ = l₁.dropLast ++ l₁.getLast hl1 :: v :: l₂ := by
      conv_lhs => rw [← List.dropLast_append_getLast hl1]
      rw [List.append_assoc, List.singleton_append]
    rw [hsplit] at hw
    exact g.adj_of_consec hw

/-- A source vertex (no in-edges) lies on no shortest `s → t` path for `s ≠ v`. -/
theorem sigmaThrough_eq_zero_of_no_in_edges {v s t : Fin n}
    (hv : ∀ u, g.adj u v ≠ true) (hsv : s ≠ v) : g.sigmaThrough s t v = 0 := by
  unfold sigmaThrough
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro p hp hc
  have hmem : v ∈ p := by simpa using hc
  have hprops := isPathFromTo_props (g.isPathFromTo_of_mem_shortestPaths hp)
  obtain ⟨u, hadj⟩ := g.exists_pred_adj hprops.1 hmem hprops.2.2.1 (Ne.symm hsv)
  exact hv u hadj

/-- **A source vertex has zero raw betweenness.** -/
theorem bcRaw_eq_zero_of_no_in_edges {v : Fin n} (hv : ∀ u, g.adj u v ≠ true) :
    g.bcRaw v = 0 := by
  unfold bcRaw
  refine Finset.sum_eq_zero fun s hs => Finset.sum_eq_zero fun t ht => ?_
  unfold pairDep
  rw [g.sigmaThrough_eq_zero_of_no_in_edges hv (Finset.ne_of_mem_erase hs)]
  simp [natRatio]

/-- **A source vertex has zero normalized betweenness.** -/
theorem bcNorm_eq_zero_of_no_in_edges {v : Fin n} (hv : ∀ u, g.adj u v ≠ true) :
    g.bcNorm v = 0 := by
  unfold bcNorm
  rw [g.bcRaw_eq_zero_of_no_in_edges hv]
  simp

/-! ### Sink dual (no out-edges) -/

/-- A non-last vertex of a walk has a successor adjacent from it. -/
private theorem exists_succ_adj {p : List (Fin n)} {v t : Fin n}
    (hw : g.isWalk p = true) (hv : v ∈ p) (hlast : p.getLast? = some t) (hvt : v ≠ t) :
    ∃ w, g.adj v w = true := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hv
  cases l₂ with
  | nil =>
    rw [List.getLast?_concat] at hlast
    exact absurd (Option.some.inj hlast) hvt
  | cons w l₂' => exact ⟨w, g.adj_of_consec hw⟩

/-- A sink vertex (no out-edges) lies on no shortest `s → t` path for `t ≠ v`. -/
theorem sigmaThrough_eq_zero_of_no_out_edges {v s t : Fin n}
    (hv : ∀ w, g.adj v w ≠ true) (htv : t ≠ v) : g.sigmaThrough s t v = 0 := by
  unfold sigmaThrough
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro p hp hc
  have hmem : v ∈ p := by simpa using hc
  have hprops := isPathFromTo_props (g.isPathFromTo_of_mem_shortestPaths hp)
  obtain ⟨w, hadj⟩ := g.exists_succ_adj hprops.1 hmem hprops.2.2.2 (Ne.symm htv)
  exact hv w hadj

/-- **A sink vertex has zero raw betweenness.** -/
theorem bcRaw_eq_zero_of_no_out_edges {v : Fin n} (hv : ∀ w, g.adj v w ≠ true) :
    g.bcRaw v = 0 := by
  unfold bcRaw
  refine Finset.sum_eq_zero fun s hs => Finset.sum_eq_zero fun t ht => ?_
  unfold pairDep
  rw [g.sigmaThrough_eq_zero_of_no_out_edges hv
      (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ht))]
  simp [natRatio]

/-- **A sink vertex has zero normalized betweenness.** -/
theorem bcNorm_eq_zero_of_no_out_edges {v : Fin n} (hv : ∀ w, g.adj v w ≠ true) :
    g.bcNorm v = 0 := by
  unfold bcNorm
  rw [g.bcRaw_eq_zero_of_no_out_edges hv]
  simp

/-! ### Grounding: a computed path where the middle dominates the ends -/

/-- Directed path `0 → 1 → 2 → 3`: vertex `0` is a source, `3` a sink. -/
def pathBC : FinDigraph 4 where
  adj := fun a b => [(0, 1), (1, 2), (2, 3)].contains (a.val, b.val)

theorem pathBC_source_zero : pathBC.bcNorm 0 = 0 :=
  pathBC.bcNorm_eq_zero_of_no_in_edges (by decide)

theorem pathBC_sink_zero : pathBC.bcNorm 3 = 0 :=
  pathBC.bcNorm_eq_zero_of_no_out_edges (by decide)

/-- The interior node `1` has strictly positive betweenness (it lies on the
shortest path from `0` to `2` and to `3`). -/
theorem pathBC_interior_pos : 0 < pathBC.bcNorm 1 := by
  have hpair : pathBC.pairDep 0 2 1 = 1 := by
    unfold FinDigraph.pairDep natRatio
    rw [show pathBC.sigmaThrough 0 2 1 = 1 from by decide,
        show pathBC.sigma 0 2 = 1 from by decide]
    norm_num
  have hraw : 0 < pathBC.bcRaw 1 := by
    unfold FinDigraph.bcRaw
    refine Finset.sum_pos' (fun s _ => Finset.sum_nonneg fun t _ => pathBC.pairDep_nonneg s t 1)
      ⟨0, by decide, Finset.sum_pos' (fun t _ => pathBC.pairDep_nonneg 0 t 1)
        ⟨2, by decide, ?_⟩⟩
    rw [hpair]; norm_num
  unfold FinDigraph.bcNorm
  rw [if_pos (by norm_num : 2 < 4)]
  exact div_pos hraw (by norm_num)

/-- **Middle dominates the ends** on a *computed* graph (not asserted literals) —
the grounded instance behind `bc_base_case_path`. -/
theorem pathBC_middle_dominates :
    pathBC.bcNorm 0 = 0 ∧ pathBC.bcNorm 3 = 0 ∧ pathBC.bcNorm 0 < pathBC.bcNorm 1 :=
  ⟨pathBC_source_zero, pathBC_sink_zero, pathBC_source_zero ▸ pathBC_interior_pos⟩

end GTSMDN.FinDigraph
