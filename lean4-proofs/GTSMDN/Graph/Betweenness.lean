/-
  GTSMDN.Graph.Betweenness
  Betweenness centrality computed from shortest-path counts, with proven
  [0,1] bounds

  BC(v)   = Σ_{s ≠ v ≠ t, s ≠ t}  σ_st(v) / σ_st          (node form)
  BC(e)   = Σ_{s ≠ t}             σ_st(e) / σ_st          (edge form)

  computed in ℚ (exact and executable), normalized by graphdb's directed
  conventions: 1/((n-1)(n-2)) for nodes (n > 2), 1/(n(n-1)) for edges
  (n > 1) — see ../../verification/README.md for the cross-implementation
  contract.

  The payoff theorems are `bcNorm_nonneg`/`bcNorm_le_one` (and the edge
  analogues): normalized BC provably lies in [0,1], so `bcOf` packages a
  graph-computed centrality into the book's bounded `BC` type with *no
  clamping* — the defensive `max 0 (min · 1)` in
  `GTSMDN.BetweennessCentrality.BC_normalized` is unnecessary for values
  that actually come from a graph.
-/

import GTSMDN.Basic
import GTSMDN.Graph.PathCount
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace GTSMDN

/-- Guarded ratio of counts: `num / den` in ℚ, and 0 when `den = 0`
(the "no path ⇒ no contribution" convention shared by every BC
implementation in the differential suite). -/
def natRatio (num den : ℕ) : ℚ :=
  if den = 0 then 0 else (num : ℚ) / (den : ℚ)

theorem natRatio_nonneg (num den : ℕ) : 0 ≤ natRatio num den := by
  unfold natRatio
  split
  · exact le_refl 0
  · positivity

theorem natRatio_le_one {num den : ℕ} (h : num ≤ den) : natRatio num den ≤ 1 := by
  unfold natRatio
  split
  · norm_num
  · next hden =>
    rw [div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hden)]
    exact_mod_cast h

namespace FinDigraph

variable {n : ℕ} (g : FinDigraph n)

/-- Pair dependency of `v`: the fraction of shortest `s → t` paths that
pass through `v` (0 if `t` is unreachable from `s`). -/
def pairDep (s t v : Fin n) : ℚ :=
  natRatio (g.sigmaThrough s t v) (g.sigma s t)

/-- Pair dependency of edge `e`: the fraction of shortest `s → t` paths
that traverse `e`. -/
def edgeDep (s t : Fin n) (e : Fin n × Fin n) : ℚ :=
  natRatio (g.sigmaEdge s t e) (g.sigma s t)

/-- Raw node betweenness: Σ over ordered pairs `s ≠ t`, both ≠ `v`. -/
def bcRaw (v : Fin n) : ℚ :=
  ∑ s ∈ Finset.univ.erase v, ∑ t ∈ (Finset.univ.erase v).erase s,
    g.pairDep s t v

/-- Raw edge betweenness: Σ over ordered pairs `s ≠ t`. -/
def ebcRaw (e : Fin n × Fin n) : ℚ :=
  ∑ s : Fin n, ∑ t ∈ Finset.univ.erase s, g.edgeDep s t e

theorem pairDep_nonneg (s t v : Fin n) : 0 ≤ g.pairDep s t v :=
  natRatio_nonneg _ _

theorem pairDep_le_one (s t v : Fin n) : g.pairDep s t v ≤ 1 :=
  natRatio_le_one (g.sigmaThrough_le_sigma s t v)

theorem edgeDep_nonneg (s t : Fin n) (e : Fin n × Fin n) :
    0 ≤ g.edgeDep s t e :=
  natRatio_nonneg _ _

theorem edgeDep_le_one (s t : Fin n) (e : Fin n × Fin n) :
    g.edgeDep s t e ≤ 1 :=
  natRatio_le_one (g.sigmaEdge_le_sigma s t e)

theorem bcRaw_nonneg (v : Fin n) : 0 ≤ g.bcRaw v :=
  Finset.sum_nonneg fun s _ =>
    Finset.sum_nonneg fun t _ => g.pairDep_nonneg s t v

theorem ebcRaw_nonneg (e : Fin n × Fin n) : 0 ≤ g.ebcRaw e :=
  Finset.sum_nonneg fun s _ =>
    Finset.sum_nonneg fun t _ => g.edgeDep_nonneg s t e

/-- Raw node BC is at most the number of admissible ordered pairs:
each of the `(n-1)(n-2)` pairs contributes at most 1. -/
theorem bcRaw_le (v : Fin n) : g.bcRaw v ≤ (((n - 1) * (n - 2) : ℕ) : ℚ) := by
  calc g.bcRaw v
      ≤ ∑ s ∈ Finset.univ.erase v,
          ∑ _t ∈ (Finset.univ.erase v).erase s, (1 : ℚ) :=
        Finset.sum_le_sum fun s _ =>
          Finset.sum_le_sum fun t _ => g.pairDep_le_one s t v
    _ = ∑ s ∈ Finset.univ.erase v,
          ((((Finset.univ.erase v).erase s).card : ℕ) : ℚ) := by
        simp [Finset.sum_const]
    _ = ∑ _s ∈ Finset.univ.erase v, (((n - 2 : ℕ) : ℕ) : ℚ) := by
        refine Finset.sum_congr rfl fun s hs => ?_
        rw [Finset.card_erase_of_mem hs,
          Finset.card_erase_of_mem (Finset.mem_univ v),
          Finset.card_univ, Fintype.card_fin, Nat.sub_sub]
    _ = (((n - 1) * (n - 2) : ℕ) : ℚ) := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ v),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact_mod_cast rfl

/-- Raw edge BC is at most the number of ordered pairs `n(n-1)`. -/
theorem ebcRaw_le (e : Fin n × Fin n) :
    g.ebcRaw e ≤ ((n * (n - 1) : ℕ) : ℚ) := by
  calc g.ebcRaw e
      ≤ ∑ s : Fin n, ∑ _t ∈ Finset.univ.erase s, (1 : ℚ) :=
        Finset.sum_le_sum fun s _ =>
          Finset.sum_le_sum fun t _ => g.edgeDep_le_one s t e
    _ = ∑ s : Fin n, (((Finset.univ.erase s).card : ℕ) : ℚ) := by
        simp [Finset.sum_const]
    _ = ∑ _s : Fin n, (((n - 1 : ℕ) : ℕ) : ℚ) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.card_erase_of_mem (Finset.mem_univ s),
          Finset.card_univ, Fintype.card_fin]
    _ = ((n * (n - 1) : ℕ) : ℚ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact_mod_cast rfl

/-- With at most two vertices there are no admissible (s, t) pairs for any
`v`, so raw node BC vanishes — exactly why graphdb skips normalization
for n ≤ 2. -/
theorem bcRaw_eq_zero_of_le_two (h : n ≤ 2) (v : Fin n) : g.bcRaw v = 0 := by
  refine Finset.sum_eq_zero fun s hs => ?_
  have hempty : (Finset.univ.erase v).erase s = ∅ := by
    rw [← Finset.card_eq_zero, Finset.card_erase_of_mem hs,
      Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ, Fintype.card_fin]
    omega
  simp [hempty]

/-- With at most one vertex there are no ordered pairs, so raw edge BC
vanishes. -/
theorem ebcRaw_eq_zero_of_le_one (h : n ≤ 1) (e : Fin n × Fin n) :
    g.ebcRaw e = 0 := by
  refine Finset.sum_eq_zero fun s _ => ?_
  have hempty : Finset.univ.erase s = ∅ := by
    rw [← Finset.card_eq_zero, Finset.card_erase_of_mem (Finset.mem_univ s),
      Finset.card_univ, Fintype.card_fin]
    omega
  simp [hempty]

/-- Normalized node BC, graphdb's directed convention: divide by
`(n-1)(n-2)` when `n > 2`. (For `n ≤ 2` raw BC is 0, so no normalization
is needed — `bcRaw_eq_zero_of_le_two`.) -/
def bcNorm (v : Fin n) : ℚ :=
  if 2 < n then g.bcRaw v / (((n - 1) * (n - 2) : ℕ) : ℚ) else g.bcRaw v

/-- Normalized edge BC, graphdb's directed convention: divide by `n(n-1)`
when `n > 1`. -/
def ebcNorm (e : Fin n × Fin n) : ℚ :=
  if 1 < n then g.ebcRaw e / ((n * (n - 1) : ℕ) : ℚ) else g.ebcRaw e

theorem bcNorm_nonneg (v : Fin n) : 0 ≤ g.bcNorm v := by
  unfold bcNorm
  split
  · exact div_nonneg (g.bcRaw_nonneg v) (by positivity)
  · exact g.bcRaw_nonneg v

/-- **Normalized node BC never exceeds 1** — the bound the book's
`BC_normalized` currently enforces by clamping is a theorem. -/
theorem bcNorm_le_one (v : Fin n) : g.bcNorm v ≤ 1 := by
  unfold bcNorm
  split
  · next h =>
    have hpos : (0 : ℚ) < (((n - 1) * (n - 2) : ℕ) : ℚ) := by
      have : 0 < (n - 1) * (n - 2) := Nat.mul_pos (by omega) (by omega)
      exact_mod_cast this
    rw [div_le_one hpos]
    exact g.bcRaw_le v
  · next h =>
    rw [g.bcRaw_eq_zero_of_le_two (by omega) v]
    norm_num

theorem ebcNorm_nonneg (e : Fin n × Fin n) : 0 ≤ g.ebcNorm e := by
  unfold ebcNorm
  split
  · exact div_nonneg (g.ebcRaw_nonneg e) (by positivity)
  · exact g.ebcRaw_nonneg e

/-- **Normalized edge BC never exceeds 1.** -/
theorem ebcNorm_le_one (e : Fin n × Fin n) : g.ebcNorm e ≤ 1 := by
  unfold ebcNorm
  split
  · next h =>
    have hpos : (0 : ℚ) < ((n * (n - 1) : ℕ) : ℚ) := by
      have : 0 < n * (n - 1) := Nat.mul_pos (by omega) (by omega)
      exact_mod_cast this
    rw [div_le_one hpos]
    exact g.ebcRaw_le e
  · next h =>
    rw [g.ebcRaw_eq_zero_of_le_one (by omega) e]
    norm_num

/-- `bcRaw` as a guarded sum over all of `Fin n × Fin n` — the shape
`Fin.sum_univ_*` can expand, used to evaluate concrete fixtures
(`GTSMDN.Graph.Fixtures`) by `simp +decide` and `norm_num`. -/
theorem bcRaw_eq_sum_univ (v : Fin n) :
    g.bcRaw v = ∑ s : Fin n, ∑ t : Fin n,
      if t ≠ s ∧ s ≠ v ∧ t ≠ v then g.pairDep s t v else 0 := by
  unfold bcRaw
  rw [show (Finset.univ.erase v : Finset (Fin n)) =
        Finset.univ.filter (· ≠ v) from (Finset.filter_ne' _ _).symm,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : s = v
  · subst hs
    simp
  · rw [if_pos hs,
      show ((Finset.univ.filter (· ≠ v)).erase s : Finset (Fin n)) =
        (Finset.univ.filter (· ≠ v)).filter (· ≠ s) from
        (Finset.filter_ne' _ _).symm,
      Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : t = v <;> by_cases hts : t = s <;> simp [ht, hts, hs]

/-- `ebcRaw` as a guarded sum over all of `Fin n × Fin n`
(see `bcRaw_eq_sum_univ`). -/
theorem ebcRaw_eq_sum_univ (e : Fin n × Fin n) :
    g.ebcRaw e = ∑ s : Fin n, ∑ t : Fin n,
      if t ≠ s then g.edgeDep s t e else 0 := by
  unfold ebcRaw
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [show (Finset.univ.erase s : Finset (Fin n)) =
        Finset.univ.filter (· ≠ s) from (Finset.filter_ne' _ _).symm,
    Finset.sum_filter]

/-- Package a graph-computed node centrality as the book's bounded `BC`
value with **no clamping**: the [0,1] bounds are theorems
(`bcNorm_nonneg`, `bcNorm_le_one`), so the defensive `max 0 (min · 1)` in
`GTSMDN.BetweennessCentrality.BC_normalized` is provably unnecessary for
values computed from an actual graph. -/
noncomputable def bcOf (v : Fin n) : BC :=
  ⟨(g.bcNorm v : ℝ),
   by exact_mod_cast g.bcNorm_nonneg v,
   by exact_mod_cast g.bcNorm_le_one v⟩

/-- Edge analogue of `bcOf`: edge centralities are bounded `BC` values
too, grounding Corollary B.1.2f's comparison of edge and node BC in one
shared type. -/
noncomputable def ebcOf (e : Fin n × Fin n) : BC :=
  ⟨(g.ebcNorm e : ℝ),
   by exact_mod_cast g.ebcNorm_nonneg e,
   by exact_mod_cast g.ebcNorm_le_one e⟩

end FinDigraph

end GTSMDN
