/-
  GTSMDN.Graph.Dependency
  Brandes' dependency recurrence, in ℚ, against the enumeration spec

  `GTSMDN.Graph.Brandes` proves the two counting pillars over ℕ with no
  division. This module divides through and assembles them into the
  recurrence Brandes' single-pass algorithm iterates:

      δ_s(v) = Σ_{w ∈ succ(v)} (σ_sv / σ_sw) · (1 + δ_s(w))

  Two divisions enter, at two different lemmas, and only one of them needs
  a hypothesis.

  * By σ_st, inside `natRatio`. That function already returns 0 when its
    denominator is 0, so the division costs a case split rather than a
    side condition.
  * By σ_sw, from pillar 3. This one is real. The condition `σ_sw ≠ 0` is
    never assumed: it follows from reachability through
    `sigma_ne_zero_of_sdist`, because a reachable vertex has at least one
    shortest path.

  `dep` is a plain `Finset` sum, not a recursive definition, so the
  recurrence is a theorem about a non-recursive object and no
  well-foundedness obligation ever reaches the ℚ layer. The executable
  accumulation that consumes this lives in `GTSMDN.Graph.BrandesFast`.

  Brandes' `1 +` is not an ad-hoc constant. It is the difference between
  removing `v` and removing `w` from the target set, which is why
  `edgeDepSrc_eq_mul` needs two applications of `Finset.sum_erase_add`.
-/

import GTSMDN.Graph.Brandes
import GTSMDN.Graph.BFS
import GTSMDN.Graph.Betweenness

namespace GTSMDN.FinDigraph

variable {n : ℕ} {g : FinDigraph n}

/-! ### Spec consequences the ℚ layer needs -/

/-- A reachable target has at least one shortest path, so σ_st ≠ 0.

This is the only source of the `≠ 0` side condition in the whole module. -/
theorem sigma_ne_zero_of_sdist {s t : Fin n} {d : ℕ}
    (h : g.sdist s t = some d) : g.sigma s t ≠ 0 := by
  obtain ⟨⟨p, hp, hlen⟩, -⟩ := sdist_eq_some_iff.mp h
  intro h0
  have : p ∈ g.shortestPaths s t := (mem_shortestPaths_iff h).mpr ⟨hp, hlen⟩
  rw [sigma, List.length_eq_zero_iff] at h0
  simp [h0] at this

/-- Every shortest `s → t` path ends at `t`, so all of them pass through it. -/
theorem sigmaThrough_self (s t : Fin n) : g.sigmaThrough s t t = g.sigma s t := by
  unfold sigmaThrough sigma
  congr 1
  refine List.filter_eq_self.mpr fun p hp => ?_
  have hl := (isPathFromTo_props (isPathFromTo_of_mem_shortestPaths hp)).2.2.2
  simpa using List.mem_of_getLast? hl

/-- No shortest `s → v` path passes through a vertex one level deeper.

If one did, `v` would sit at distance `dv` and also at `≥ dv + 1`. -/
theorem sigmaThrough_eq_zero_of_deeper {s v w : Fin n} {dv : ℕ}
    (hsv : g.sdist s v = some dv) (hsw : g.sdist s w = some (dv + 1)) :
    g.sigmaThrough s v w = 0 := by
  by_contra hne
  obtain ⟨dw, dwv, hdw, hdwv, hsum⟩ := split_levels_of_sigmaThrough_ne_zero hsv hne
  have : dw = dv + 1 := Option.some.inj (hdw.symm.trans hsw)
  have h1 : 1 ≤ dwv := sdist_pos hdwv
  omega

/-! ### `natRatio` arithmetic -/

/-- `natRatio` is real division once the denominator is nonzero. -/
theorem natRatio_eq_div {num den : ℕ} (h : den ≠ 0) :
    natRatio num den = (num : ℚ) / (den : ℚ) := by
  unfold natRatio
  rw [if_neg h]

/-- `natRatio` distributes over a sum of numerators. -/
theorem natRatio_sum {ι : Type*} (S : Finset ι) (f : ι → ℕ) (den : ℕ) :
    natRatio (∑ i ∈ S, f i) den = ∑ i ∈ S, natRatio (f i) den := by
  unfold natRatio
  by_cases h : den = 0
  · simp [h]
  · simp only [if_neg h, Nat.cast_sum, div_eq_mul_inv]
    exact Finset.sum_mul _ _ _

/-! ### Pair-dependency facts -/

/-- A reachable vertex carries all of its own shortest paths. -/
theorem pairDep_self {s w : Fin n} {dw : ℕ} (hsw : g.sdist s w = some dw) :
    g.pairDep s w w = 1 := by
  unfold pairDep
  rw [sigmaThrough_self, natRatio_eq_div (sigma_ne_zero_of_sdist hsw)]
  exact div_self (Nat.cast_ne_zero.mpr (sigma_ne_zero_of_sdist hsw))

/-- A deeper vertex contributes nothing to a shallower target. -/
theorem pairDep_eq_zero_of_deeper {s v w : Fin n} {dv : ℕ}
    (hsv : g.sdist s v = some dv) (hsw : g.sdist s w = some (dv + 1)) :
    g.pairDep s v w = 0 := by
  unfold pairDep
  rw [sigmaThrough_eq_zero_of_deeper hsv hsw]
  simp [natRatio]

/-! ### The shortest-path successor set

The dual of `preds` in `GTSMDN.Graph.Recurrence`. Membership is stated to
match the hypotheses of pillars 3 and 4 exactly, so the recurrence proof
never has to unfold the filter. -/

/-- Shortest-path successors of `v` from source `s`: out-neighbours one
BFS level deeper. -/
def succs (g : FinDigraph n) (s v : Fin n) (dv : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun w => g.adj v w = true ∧ g.sdist s w = some (dv + 1))

@[simp] theorem mem_succs {s v w : Fin n} {dv : ℕ} :
    w ∈ g.succs s v dv ↔ g.adj v w = true ∧ g.sdist s w = some (dv + 1) := by
  simp [succs]

/-! ### The accumulated dependencies

Both are plain `Finset` sums. Nothing here recurses, so the recurrence
below is a theorem about a non-recursive object. -/

/-- δ_s(v): the pair dependency of `v` accumulated over every target
other than `v` itself. -/
def dep (g : FinDigraph n) (s v : Fin n) : ℚ :=
  ∑ t ∈ Finset.univ.erase v, g.pairDep s t v

/-- δ_s(v, w): the same accumulation for an out-edge of `v`. -/
def edgeDepSrc (g : FinDigraph n) (s : Fin n) (e : Fin n × Fin n) : ℚ :=
  ∑ t ∈ Finset.univ.erase e.1, g.edgeDep s t e

/-! ### Pillar 1 in ℚ -/

/-- The guarded ratio distributes over the successor partition.

No hypothesis about σ_st is needed: `natRatio` returns 0 on a zero
denominator, so the division is a case split rather than a side
condition. -/
theorem pairDep_eq_sum_edgeDep {s t v : Fin n} (hvt : v ≠ t) :
    g.pairDep s t v = ∑ w : Fin n, g.edgeDep s t (v, w) := by
  unfold pairDep edgeDep
  rw [sigmaThrough_eq_sum_sigmaEdge hvt, natRatio_sum]

/-- The source dependency splits over the out-edges of `v`. -/
theorem dep_eq_sum_edgeDepSrc (s v : Fin n) :
    g.dep s v = ∑ w : Fin n, g.edgeDepSrc s (v, w) := by
  unfold dep edgeDepSrc
  -- `show` reduces the `(v, w).1` projection so the sums can be swapped.
  show _ = ∑ w : Fin n, ∑ t ∈ Finset.univ.erase v, g.edgeDep s t (v, w)
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t ht =>
    pairDep_eq_sum_edgeDep (Ne.symm (Finset.ne_of_mem_erase ht))

/-! ### Pillar 3 in ℚ

The one place a real division happens. Pillar 3 is an ℕ identity with no
division at all, and dividing it by σ_sw · σ_st recovers Brandes'
summand. The condition `σ_sw ≠ 0` is discharged from reachability, never
assumed.

Note this holds for **every** `t`, with no exclusion. At `t = w` the
factor `pairDep s w w` is 1 by `pairDep_self`. At `t = v` both sides
vanish by `sigmaThrough_eq_zero_of_deeper`. That uniformity removes a
large amount of case bookkeeping downstream. -/
theorem edgeDep_eq_mul_pairDep {s t v w : Fin n} {dv : ℕ}
    (hsv : g.sdist s v = some dv) (hsw : g.sdist s w = some (dv + 1))
    (hadj : g.adj v w = true) :
    g.edgeDep s t (v, w)
      = (g.sigma s v : ℚ) / (g.sigma s w : ℚ) * g.pairDep s t w := by
  have hswne : (g.sigma s w : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (sigma_ne_zero_of_sdist hsw)
  have hcast : (g.sigmaEdge s t (v, w) : ℚ) * (g.sigma s w : ℚ)
      = (g.sigma s v : ℚ) * (g.sigmaThrough s t w : ℚ) := by
    exact_mod_cast congrArg (fun k : ℕ => (k : ℚ))
      (sigmaEdge_mul_eq_mul_sigmaThrough hsv hsw hadj (t := t))
  unfold edgeDep pairDep natRatio
  by_cases hst : g.sigma s t = 0
  · simp [hst]
  · have hstne : (g.sigma s t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hst
    rw [if_neg hst, if_neg hst, div_mul_div_comm,
      div_eq_div_iff hstne (mul_ne_zero hswne hstne)]
    linear_combination (g.sigma s t : ℚ) * hcast

/-! ### Where Brandes' `1 +` comes from

It is not a constant anybody chose. Removing `v` from the target set and
removing `w` from it differ by exactly one term, and that term is
`pairDep s w w = 1`. The two lemmas below are the two halves. -/

/-- Erasing `w` from its own target set costs exactly 1. -/
theorem sum_pairDep_erase_self {s w : Fin n} {dw : ℕ}
    (hsw : g.sdist s w = some dw) :
    ∑ t ∈ Finset.univ.erase w, g.pairDep s t w + 1 = ∑ t : Fin n, g.pairDep s t w := by
  rw [← pairDep_self hsw]
  exact Finset.sum_erase_add _ _ (Finset.mem_univ w)

/-- Erasing a shallower `v` from `w`'s target set costs nothing. -/
theorem sum_pairDep_erase_deeper {s v w : Fin n} {dv : ℕ}
    (hsv : g.sdist s v = some dv) (hsw : g.sdist s w = some (dv + 1)) :
    ∑ t ∈ Finset.univ.erase v, g.pairDep s t w = ∑ t : Fin n, g.pairDep s t w := by
  rw [← Finset.sum_erase_add Finset.univ (fun t => g.pairDep s t w) (Finset.mem_univ v),
    pairDep_eq_zero_of_deeper hsv hsw, add_zero]

/-- **Brandes' summand.** For a successor `w` of `v`, the accumulated edge
dependency is `(σ_sv / σ_sw) · (1 + δ_s(w))`. -/
theorem edgeDepSrc_eq_mul {s v w : Fin n} {dv : ℕ}
    (hsv : g.sdist s v = some dv) (hsw : g.sdist s w = some (dv + 1))
    (hadj : g.adj v w = true) :
    g.edgeDepSrc s (v, w)
      = (g.sigma s v : ℚ) / (g.sigma s w : ℚ) * (1 + g.dep s w) := by
  unfold edgeDepSrc dep
  show ∑ t ∈ Finset.univ.erase v, g.edgeDep s t (v, w) = _
  rw [Finset.sum_congr rfl (fun t _ => edgeDep_eq_mul_pairDep hsv hsw hadj),
    ← Finset.mul_sum]
  congr 1
  rw [sum_pairDep_erase_deeper hsv hsw, ← sum_pairDep_erase_self hsw]
  ring

/-- Pillar 4 in ℚ: edges to non-successors carry nothing, so a sum over all
of `Fin n` already equals Brandes' sum over the successor set. -/
theorem edgeDepSrc_eq_zero_of_not_succ {s v w : Fin n} {dv : ℕ}
    (hsv : g.sdist s v = some dv) (h : w ∉ g.succs s v dv) :
    g.edgeDepSrc s (v, w) = 0 := by
  unfold edgeDepSrc
  show ∑ t ∈ Finset.univ.erase v, g.edgeDep s t (v, w) = 0
  refine Finset.sum_eq_zero fun t _ => ?_
  unfold edgeDep
  rw [sigmaEdge_eq_zero_of_not_succ hsv (by simpa using h)]
  simp [natRatio]

/-! ### The recurrence -/

/-- An unreachable vertex carries no dependency. -/
theorem dep_eq_zero_of_sdist_none {s v : Fin n} (h : g.sdist s v = none) :
    g.dep s v = 0 := by
  unfold dep
  refine Finset.sum_eq_zero fun t _ => ?_
  unfold pairDep
  suffices hz : g.sigmaThrough s t v = 0 by simp [hz, natRatio]
  cases hst : g.sdist s t with
  | none => exact sigmaThrough_eq_zero_of_sdist_none hst
  | some d =>
    by_contra hne
    obtain ⟨dv, -, hdv, -, -⟩ := split_levels_of_sigmaThrough_ne_zero hst hne
    rw [h] at hdv
    simp at hdv

/-- **Brandes' dependency recurrence** (his Lemma 4), machine-checked
against the enumeration spec rather than assumed. -/
theorem dep_eq_sum_succs {s v : Fin n} {dv : ℕ} (hsv : g.sdist s v = some dv) :
    g.dep s v = ∑ w ∈ g.succs s v dv,
      natRatio (g.sigma s v) (g.sigma s w) * (1 + g.dep s w) := by
  rw [dep_eq_sum_edgeDepSrc, ← Finset.sum_subset
    (Finset.subset_univ (g.succs s v dv))
    (fun w _ hw => edgeDepSrc_eq_zero_of_not_succ hsv hw)]
  refine Finset.sum_congr rfl fun w hw => ?_
  obtain ⟨hadj, hsw⟩ := mem_succs.mp hw
  rw [edgeDepSrc_eq_mul hsv hsw hadj, natRatio_eq_div (sigma_ne_zero_of_sdist hsw)]

/-- The same recurrence in the textbook division form. -/
theorem dep_eq_sum_succs_div {s v : Fin n} {dv : ℕ} (hsv : g.sdist s v = some dv) :
    g.dep s v = ∑ w ∈ g.succs s v dv,
      (g.sigma s v : ℚ) / (g.sigma s w : ℚ) * (1 + g.dep s w) := by
  rw [dep_eq_sum_succs hsv]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [natRatio_eq_div (sigma_ne_zero_of_sdist (mem_succs.mp hw).2)]

/-! ### The bridge back to the spec -/

/-- The source pair contributes nothing to any other vertex: the only
shortest `s → s` path is `[s]`, which does not contain `v ≠ s`. -/
theorem pairDep_source_eq_zero {s v : Fin n} (h : s ≠ v) : g.pairDep s s v = 0 := by
  unfold pairDep
  suffices hz : g.sigmaThrough s s v = 0 by simp [hz, natRatio]
  by_contra hne
  obtain ⟨dv, dt, hdv, hdt, hsum⟩ :=
    split_levels_of_sigmaThrough_ne_zero (sdist_self s) hne
  have h1 : 1 ≤ dv := sdist_pos hdv
  have h2 : 1 ≤ dt := sdist_pos hdt
  have : dv = 1 := by omega
  exact h (eq_of_sdist_eq_one (this ▸ hdv)).symm

/-- **Raw betweenness is the dependency summed over sources.**

This is what makes the accumulation worth building: one backward sweep per
source replaces the sum over every `(s, t)` pair. -/
theorem bcRaw_eq_sum_dep (v : Fin n) :
    g.bcRaw v = ∑ s ∈ Finset.univ.erase v, g.dep s v := by
  unfold bcRaw dep
  refine Finset.sum_congr rfl fun s hs => ?_
  have hsv : s ≠ v := Finset.ne_of_mem_erase hs
  exact Finset.sum_subset (Finset.erase_subset _ _) fun t ht hnt => by
    have hts : t = s := by
      by_contra hne
      exact hnt (Finset.mem_erase.mpr ⟨hne, ht⟩)
    subst hts
    exact pairDep_source_eq_zero hsv

end GTSMDN.FinDigraph
