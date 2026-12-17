/-
  GTSMDN.Graph.Brandes
  The two counting pillars of Brandes' dependency accumulation

  Brandes' single-pass algorithm rests on rewriting the pair dependency
  δ_st(v) = σ_st(v)/σ_st as a sum over v's shortest-path successors.
  Against the enumeration spec, that rewrite reduces to two facts about
  raw counts, proven here with no division:

  * `sigmaThrough_eq_sum_sigmaEdge` — every shortest path through an
    interior `v` leaves it through exactly one edge, so
    σ_st(v) = Σ_w σ_st(v, w);
  * `sigmaEdge_mul_eq_mul_sigmaThrough` — for a successor `w` of `v`
    (adjacent, one BFS level deeper), σ_st(v,w) · σ_sw = σ_sv · σ_st(w),
    the multiplicative form of the summand (σ_sv/σ_sw)(1 + δ_s(w)).

  `sigmaEdge_eq_zero_of_not_succ` closes the partition: edges to
  non-successors contribute nothing, so the sum over all of `Fin n` is
  already the sum over the successor set Brandes iterates.
-/

import GTSMDN.Graph.Split
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace GTSMDN.FinDigraph

variable {n : ℕ} {g : FinDigraph n}

/-! ### The unique next vertex on a duplicate-free path -/

private theorem left_mem_of_mem_edgesOf {p : List (Fin n)} {a b : Fin n}
    (h : (a, b) ∈ edgesOf p) : a ∈ p := by
  obtain ⟨l₁, l₂, rfl⟩ := mem_edgesOf_iff.mp h
  simp

private theorem right_mem_of_mem_edgesOf {p : List (Fin n)} {a b : Fin n}
    (h : (a, b) ∈ edgesOf p) : b ∈ p := by
  obtain ⟨l₁, l₂, rfl⟩ := mem_edgesOf_iff.mp h
  simp

/-- Two decompositions of a list at the same absent-from-prefix element
agree on their tails. -/
private theorem tail_eq_of_append_cons {v : Fin n} :
    ∀ (l₁ m₁ : List (Fin n)) {r₁ r₂ : List (Fin n)},
      l₁ ++ v :: r₁ = m₁ ++ v :: r₂ → v ∉ l₁ → v ∉ m₁ → r₁ = r₂ := by
  intro l₁
  induction l₁ with
  | nil =>
    intro m₁ r₁ r₂ h _ hm
    cases m₁ with
    | nil => simpa using h
    | cons b m₁ =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd (h.1 ▸ List.mem_cons_self) hm
  | cons a l₁ ih =>
    intro m₁ r₁ r₂ h hl hm
    cases m₁ with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      exact absurd (h.1.symm ▸ List.mem_cons_self) hl
    | cons b m₁ =>
      simp only [List.cons_append, List.cons.injEq] at h
      exact ih m₁ h.2 (fun hv => hl (List.mem_cons_of_mem _ hv))
        (fun hv => hm (List.mem_cons_of_mem _ hv))

/-- On a duplicate-free list, an element has at most one successor. -/
private theorem next_eq_of_nodup {p : List (Fin n)} {v w w' : Fin n}
    (hnd : p.Nodup) (h : (v, w) ∈ edgesOf p) (h' : (v, w') ∈ edgesOf p) :
    w = w' := by
  obtain ⟨l₁, l₂, rfl⟩ := mem_edgesOf_iff.mp h
  obtain ⟨m₁, m₂, heq⟩ := mem_edgesOf_iff.mp h'
  have hvl : v ∉ l₁ := fun hv =>
    (List.nodup_append.mp hnd).2.2 v hv v List.mem_cons_self rfl
  have hvm : v ∉ m₁ := fun hv =>
    (List.nodup_append.mp (heq ▸ hnd)).2.2 v hv v List.mem_cons_self rfl
  have htail := tail_eq_of_append_cons l₁ m₁ heq hvl hvm
  injection htail

/-- A non-final element of a list has a successor. -/
private theorem exists_next_of_mem {p : List (Fin n)} {v t : Fin n}
    (hv : v ∈ p) (hlast : p.getLast? = some t) (hvt : v ≠ t) :
    ∃ w, (v, w) ∈ edgesOf p := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hv
  cases l₂ with
  | nil =>
    rw [List.getLast?_concat] at hlast
    exact absurd (Option.some.inj hlast) hvt
  | cons w l₂ => exact ⟨w, mem_edgesOf_iff.mpr ⟨l₁, l₂, rfl⟩⟩

/-! ### Pillar 1: the successor partition -/

/-- Per-path counting step: a duplicate-free path not ending at `v`
contains `v` iff it contains exactly one edge out of `v`. -/
private theorem sum_ite_next {p : List (Fin n)} {v t : Fin n}
    (hnd : p.Nodup) (hlast : p.getLast? = some t) (hvt : v ≠ t) :
    (∑ w : Fin n, if (v, w) ∈ edgesOf p then 1 else 0)
      = if v ∈ p then 1 else 0 := by
  by_cases hv : v ∈ p
  · obtain ⟨w₀, hw₀⟩ := exists_next_of_mem hv hlast hvt
    rw [if_pos hv, Finset.sum_eq_single w₀]
    · rw [if_pos hw₀]
    · intro w _ hne
      exact if_neg fun h => hne (next_eq_of_nodup hnd h hw₀)
    · intro h
      exact absurd (Finset.mem_univ w₀) h
  · rw [if_neg hv]
    exact Finset.sum_eq_zero fun w _ =>
      if_neg fun h => hv (left_mem_of_mem_edgesOf h)

/-- `sum_ite_next` with the `Bool` conditions that `List.countP` exposes. -/
private theorem sum_ite_next' {p : List (Fin n)} {v t : Fin n}
    (hnd : p.Nodup) (hlast : p.getLast? = some t) (hvt : v ≠ t) :
    (∑ w : Fin n, if (edgesOf p).contains (v, w) = true then 1 else 0)
      = if p.contains v = true then 1 else 0 := by
  simpa using sum_ite_next hnd hlast hvt

/-- List-level partition: over any list of duplicate-free paths ending at
`t ≠ v`, the paths containing `v` are counted exactly once each by the
per-out-edge filters. -/
private theorem length_filter_partition {t v : Fin n} (hvt : v ≠ t)
    {L : List (List (Fin n))}
    (hL : ∀ p ∈ L, p.Nodup ∧ p.getLast? = some t) :
    (L.filter (·.contains v)).length
      = ∑ w : Fin n,
          (L.filter (fun p => (edgesOf p).contains (v, w))).length := by
  induction L with
  | nil => simp
  | cons p L ih =>
    have hp := hL p List.mem_cons_self
    have ihL := ih fun q hq => hL q (List.mem_cons_of_mem _ hq)
    simp only [← List.countP_eq_length_filter] at ihL ⊢
    simp only [List.countP_cons]
    rw [Finset.sum_add_distrib, ← ihL, ← sum_ite_next' hp.1 hp.2 hvt]

/-- **The successor partition** (Brandes' first counting pillar): every
shortest `s → t` path through `v ≠ t` leaves `v` through exactly one
edge, so the through-count is the sum of the per-out-edge counts. -/
theorem sigmaThrough_eq_sum_sigmaEdge {s t v : Fin n} (hvt : v ≠ t) :
    g.sigmaThrough s t v = ∑ w : Fin n, g.sigmaEdge s t (v, w) := by
  unfold sigmaThrough sigmaEdge
  exact length_filter_partition hvt fun p hp =>
    have h := isPathFromTo_props (isPathFromTo_of_mem_shortestPaths hp)
    ⟨h.2.1, h.2.2.2⟩

/-! ### Pillar 2: the edge–node relation -/

/-- A path traversing the edge `(v, w)` passes through `w`, so the edge
count never exceeds the through-count of its head. -/
theorem sigmaEdge_le_sigmaThrough (s t v w : Fin n) :
    g.sigmaEdge s t (v, w) ≤ g.sigmaThrough s t w := by
  unfold sigmaEdge sigmaThrough
  simp only [← List.countP_eq_length_filter]
  refine List.countP_mono_left fun p _ hc => ?_
  have h : (v, w) ∈ edgesOf p := by simpa using hc
  simpa using right_mem_of_mem_edgesOf h

/-- **The edge–node relation** (Brandes' second counting pillar) in
multiplicative form, no division: for a successor `w` of `v` (adjacent
and one BFS level deeper), σ_st(v,w) · σ_sw = σ_sv · σ_st(w). Dividing
by σ_sw · σ_st recovers the summand (σ_sv/σ_sw) · δ-contribution of
Brandes' accumulation. -/
theorem sigmaEdge_mul_eq_mul_sigmaThrough {s t v w : Fin n} {dv : ℕ}
    (hsv : g.sdist s v = some dv) (hsw : g.sdist s w = some (dv + 1))
    (hadj : g.adj v w = true) :
    g.sigmaEdge s t (v, w) * g.sigma s w
      = g.sigma s v * g.sigmaThrough s t w := by
  cases hst : g.sdist s t with
  | none =>
    rw [sigmaEdge_eq_zero_of_sdist_none hst,
      sigmaThrough_eq_zero_of_sdist_none hst]
    simp
  | some d =>
    by_cases hw : g.sigmaThrough s t w = 0
    · have h0 : g.sigmaEdge s t (v, w) = 0 :=
        Nat.le_zero.mp (hw ▸ sigmaEdge_le_sigmaThrough s t v w)
      rw [h0, hw]
      simp
    · obtain ⟨dw, dt, hdw, hdt, hsum⟩ :=
        split_levels_of_sigmaThrough_ne_zero hst hw
      have hdw' : dw = dv + 1 := Option.some.inj (hdw.symm.trans hsw)
      subst hdw'
      have hsum' : dv + dt = d := by omega
      rw [sigmaEdge_eq_mul hst hsv hdt hsum' hadj,
        sigmaThrough_eq_mul hst hsw hdt hsum,
        mul_assoc, mul_comm (g.sigma w t) (g.sigma s w)]

/-- Edges out of `v` that do not step to a successor (adjacent, exactly
one level deeper) carry no shortest paths — so summing the partition over
all of `Fin n` already equals Brandes' sum over the successor set. -/
theorem sigmaEdge_eq_zero_of_not_succ {s t v w : Fin n} {dv : ℕ}
    (hsv : g.sdist s v = some dv)
    (h : ¬(g.adj v w = true ∧ g.sdist s w = some (dv + 1))) :
    g.sigmaEdge s t (v, w) = 0 := by
  by_contra hne
  apply h
  obtain ⟨hadj, d, da, db, hst, hda, hdb, hsum⟩ :=
    split_levels_of_sigmaEdge_ne_zero hne
  have hda' : da = dv := Option.some.inj (hda.symm.trans hsv)
  refine ⟨hadj, ?_⟩
  have hwne : g.sigmaThrough s t w ≠ 0 := fun h0 =>
    hne (Nat.le_zero.mp (h0 ▸ sigmaEdge_le_sigmaThrough s t v w))
  obtain ⟨dw, dt, hdw, hdt, hsum'⟩ :=
    split_levels_of_sigmaThrough_ne_zero hst hwne
  have hdt' : dt = db := Option.some.inj (hdt.symm.trans hdb)
  have hdw' : dw = dv + 1 := by omega
  rw [← hdw']
  exact hdw

end GTSMDN.FinDigraph
