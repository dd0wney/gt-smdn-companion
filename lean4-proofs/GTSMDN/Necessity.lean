/-
  GTSMDN.Necessity
  Each hypothesis is load-bearing, and here is the instance that proves it.

  Why this file exists
  --------------------
  `scripts/proof_search` reads the Lean linter's unused-variable warnings and
  proposes dropping hypotheses the proof never mentions. That is a syntactic
  test and it is the easy half. The hard half is a hypothesis the proof *does*
  mention and does not need -- used to discharge a side goal another hypothesis
  already implies, say. Nothing catches that, and a proof that still compiles
  after you weaken it was never using what you thought.

  The semantic test is a counterexample: drop the hypothesis, and exhibit
  values where the remaining statement is false. That is the MC/DC analogue for
  a proof, and it says something the linter cannot -- that this condition
  *independently* affects the outcome.

  An example is B.7.6b. The header of `Entropy.lean` describes, as prose, the
  counterexample that justifies the hypothesis `h_max_floor`. A comment is not
  checked, so weakening `h_max_floor` would fail nothing.

  This file starts by making that one counterexample a checked theorem, then
  does the same for the theorem's other hypothesis.
-/

import GTSMDN.Basic
import GTSMDN.Entropy
import GTSMDN.PriorityFlow
import GTSMDN.GTRQ
import GTSMDN.Patching
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace GTSMDN.Necessity

open GTSMDN
open GTSMDN.Entropy

/-! ## Theorem B.7.6b: `max_dominates_avg`

Both hypotheses are necessary, and each fails for a different reason. -/

/-- Drop `h_max_floor` and the statement is false.

    This is exactly the counterexample recorded in `Entropy.lean`'s header,
    now checked: `max_cvss = weighted_sum = 0` and `N = 1`. The conclusion asks
    for `0 ≥ clamp 0 E_MIN E_MAX`, and `clamp` raises its argument up to
    `E_MIN = 0.01`, so it asks for `0 ≥ 0.01`.

    Without a floor on `max_cvss`, the inequality is refuted by a
    vulnerability set that scores zero. -/
theorem max_floor_hypothesis_is_load_bearing :
    ¬ ∀ (max_cvss weighted_sum : ℝ) (N : ℕ),
        weighted_sum / N ≤ max_cvss →
        max_cvss / 10 ≥ clamp (weighted_sum / (10 * N)) E_MIN E_MAX := by
  intro h
  have hbad := h 0 0 1 (by norm_num)
  rw [ge_iff_le] at hbad
  -- `clamp` never returns less than its floor, and the floor is positive.
  have hle : E_MIN ≤ (0 : ℝ) / 10 :=
    le_trans (clamp_bounds _ E_MIN E_MAX (le_of_lt E_MIN_lt_E_MAX)).1 hbad
  rw [zero_div] at hle
  exact absurd hle (not_le.mpr E_MIN_pos)

/-- Drop `h_dominates` and the statement is false, for an unrelated reason.

    Take `max_cvss = 10 * E_MIN`, which meets the floor exactly, and a weighted
    sum of `10 * E_MAX` over one vulnerability. The average then sits at the
    ceiling, `clamp` returns `E_MAX`, and the conclusion asks for
    `E_MIN ≥ E_MAX`.

    That the two hypotheses fail on different witnesses is the point. Neither
    is implied by the other, and each independently affects the outcome. -/
theorem dominance_hypothesis_is_load_bearing :
    ¬ ∀ (max_cvss weighted_sum : ℝ) (N : ℕ),
        E_MIN ≤ max_cvss / 10 →
        max_cvss / 10 ≥ clamp (weighted_sum / (10 * N)) E_MIN E_MAX := by
  intro h
  have hten : (10 : ℝ) * E_MIN / 10 = E_MIN := by ring
  have hbad := h (10 * E_MIN) (10 * E_MAX) 1 (le_of_eq hten.symm)
  have harg : (10 * E_MAX) / (10 * ((1 : ℕ) : ℝ)) = E_MAX := by
    push_cast
    ring
  rw [ge_iff_le, harg, hten] at hbad
  -- At the ceiling, `clamp` returns the ceiling.
  have hclamp : clamp E_MAX E_MIN E_MAX = E_MAX := by
    unfold clamp
    rw [min_self, max_eq_right (le_of_lt E_MIN_lt_E_MAX)]
  rw [hclamp] at hbad
  exact absurd hbad (not_le.mpr E_MIN_lt_E_MAX)

/-- And the theorem itself still holds at the witnesses used above, wherever
    its own hypotheses are met. Without this the two results above would be
    consistent with the theorem being false everywhere, which is a different
    and much worse situation. -/
theorem the_theorem_still_holds_where_its_hypotheses_do :
    (1 : ℝ) / 10 ≥ clamp ((1 : ℝ) / (10 * (1 : ℕ))) E_MIN E_MAX :=
  max_dominates_avg 1 1 1 (by norm_num) (by norm_num [E_MIN])

/-! ## `clamp_bounds`

Only half the conclusion needs the hypothesis, which is worth knowing. -/

/-- Drop `h : lo ≤ hi` and the upper bound fails.

    `clamp x lo hi` is `max lo (min x hi)`, so it never returns less than `lo`
    and the *lower* bound holds whatever the order of `lo` and `hi`. The upper
    bound is the half that needs the hypothesis: at `lo = 1` and `hi = 0` the
    clamp returns 1 and the conclusion asks for `1 ≤ 0`.

    So `h` is load-bearing for one conjunct and inert for the other. A reader
    of the statement cannot see that, and `clamp_lower_needs_nothing` below
    records it. -/
theorem clamp_order_hypothesis_is_load_bearing :
    ¬ ∀ (x lo hi : ℝ), lo ≤ clamp x lo hi ∧ clamp x lo hi ≤ hi := by
  intro h
  have hbad := (h 0 1 0).2
  -- `clamp 0 1 0 = max 1 (min 0 0) = 1`.
  rw [clamp, min_self, max_eq_left zero_le_one] at hbad
  exact absurd hbad (not_le.mpr one_pos)

/-- The lower bound of `clamp_bounds`, with no ordering hypothesis at all.

    Not a counterexample: the opposite. It marks the part of `clamp_bounds`
    that `h` does not earn, so that if the statement is ever split, this is
    already proved. -/
theorem clamp_lower_needs_nothing (x lo hi : ℝ) : lo ≤ clamp x lo hi :=
  le_max_left lo (min x hi)

/-! ## Priority Flow (Theorem D.2.1)

The book's central prescriptive claim, so each hypothesis of each part is held
to account here. Every counterexample reuses `diodeExample`, the two-node
OT/IT architecture already in `PriorityFlow.lean`: OT at priority 1000, IT at
10, one permitted flow OT → IT.

A pattern worth naming. Several of these theorems have exactly one hypothesis,
and dropping it leaves a universally quantified claim that is false on the
smallest architecture anyone would draw. That is not a weak result. It is the
statement that the hypothesis carries the entire content, which is what one
would want to know about a theorem quoted as a security property. -/

private def hi : diodeExample.Node := true
private def lo : diodeExample.Node := false

/-- The one permitted flow, as a propagation path. -/
private theorem hi_reaches_lo : diodeExample.Reaches hi lo :=
  Relation.ReflTransGen.single ⟨rfl, rfl⟩

/-- And nothing comes back, which is the property Priority Flow buys. -/
private theorem lo_cannot_reach_hi : ¬ diodeExample.Reaches lo hi := by
  apply diodeExample.no_upstream
  show (10 : ℝ) < 1000
  norm_num

/-- `reaches_trans` without its first path. -/
theorem reaches_trans_first_path_is_load_bearing :
    ¬ ∀ (A : PriorityFlowArch) (a b c : A.Node), A.Reaches b c → A.Reaches a c := by
  intro h
  exact lo_cannot_reach_hi (h diodeExample lo hi hi (Relation.ReflTransGen.refl))

/-- `reaches_trans` without its second path. -/
theorem reaches_trans_second_path_is_load_bearing :
    ¬ ∀ (A : PriorityFlowArch) (a b c : A.Node), A.Reaches a b → A.Reaches a c := by
  intro h
  exact lo_cannot_reach_hi (h diodeExample lo lo hi (Relation.ReflTransGen.refl))

/-- `priority_antitone` without its path. Priority is then claimed to fall
    between any two systems whatever, which is false in the direction that
    matters: IT does not outrank OT. -/
theorem priority_antitone_path_is_load_bearing :
    ¬ ∀ (A : PriorityFlowArch) (a b : A.Node), A.priority b ≤ A.priority a := by
  intro h
  have hbad := h diodeExample lo hi
  simp only [diodeExample, hi, lo, if_true, if_false] at hbad
  norm_num at hbad

/-- `priority_strict_or_eq` without its path. -/
theorem priority_strict_or_eq_path_is_load_bearing :
    ¬ ∀ (A : PriorityFlowArch) (a b : A.Node),
        A.priority b < A.priority a ∨ a = b := by
  intro h
  rcases h diodeExample lo hi with hlt | heq
  · simp only [diodeExample, hi, lo, if_true, if_false] at hlt
    norm_num at hlt
  · exact absurd heq (by simp [hi, lo])

/-- `no_upstream` without its priority ordering. What remains says no system
    reaches any system, which reflexivity refutes at once. -/
theorem no_upstream_ordering_is_load_bearing :
    ¬ ∀ (A : PriorityFlowArch) (low high : A.Node), ¬ A.Reaches low high := by
  intro h
  exact h diodeExample lo lo (Relation.ReflTransGen.refl)

/-- `flow_acyclic` without its flow edge. Same shape as the case above, and
    for the same reason: reflexivity is a propagation path. -/
theorem flow_acyclic_edge_is_load_bearing :
    ¬ ∀ (A : PriorityFlowArch) (a b : A.Node), ¬ A.Reaches b a := by
  intro h
  exact h diodeExample lo lo (Relation.ReflTransGen.refl)

/-- `reaches_antisymm` without its forward path. -/
theorem reaches_antisymm_forward_path_is_load_bearing :
    ¬ ∀ (A : PriorityFlowArch) (a b : A.Node), A.Reaches b a → a = b := by
  intro h
  exact absurd (h diodeExample lo hi hi_reaches_lo) (by simp [hi, lo])

/-- `reaches_antisymm` without its return path. This is the one that matters
    operationally: without it the theorem would say a single downhill flow
    makes two systems the same system. -/
theorem reaches_antisymm_return_path_is_load_bearing :
    ¬ ∀ (A : PriorityFlowArch) (a b : A.Node), A.Reaches a b → a = b := by
  intro h
  exact absurd (h diodeExample hi lo hi_reaches_lo) (by simp [hi, lo])

/-! ## Counterexamples that bound the book's claims

Each theorem below exhibits a small concrete case in which a statement fails
once one hypothesis is removed, or in which a nearby quantity behaves
differently from the one the book defines. The cases show which hypotheses
are needed and which statements are not theorems. The witnesses are small on
purpose: two vulnerabilities, one plant, exact rationals.

Witness values are exact rationals and every numeral bound is closed
structurally where a decimal (`E_MIN`, `E_MAX`) is involved. -/

section Review

open Classical
open GTSMDN.GTRQ

private noncomputable def v0 : Vulnerability := ⟨0, le_refl _, by norm_num⟩
private noncomputable def v2 : Vulnerability := ⟨2, by norm_num, by norm_num⟩
private noncomputable def v8 : Vulnerability := ⟨8, by norm_num, by norm_num⟩
private noncomputable def v10 : Vulnerability := ⟨10, by norm_num, le_refl _⟩
private noncomputable def w1 : Weight := ⟨1, one_pos, le_refl _⟩
private noncomputable def wHalf : Weight := ⟨1 / 2, by norm_num, by norm_num⟩

private lemma E_max_unit (v : Unit → Vulnerability) :
    E_max (Finset.univ : Finset Unit) ∅ v = (v ()).cvss / 10 := by
  unfold E_max; simp [cvssNN]; rfl

/-- With the only CVE patched, `E_max` is `0`. -/
private lemma E_max_unit_patched (v : Unit → Vulnerability) :
    E_max (Finset.univ : Finset Unit) {()} v = 0 :=
  E_max_of_all_patched _ _ v (Finset.subset_univ _)

/-! ### Theorem B.7.5a: patching under a renormalised `N` -/

/-- The mean weighted severity of the CVEs that are **not** patched,
    `Σ_{i ∈ T \ P} CVSS_i w_i / (10 |T \ P|)`.

    **The book does not use this quantity.** `E_avg` keeps the tracked count
    `N = |T|` fixed, so a patched CVE stays in the denominator and contributes
    zero. This is the quantity one gets if `N` is allowed to shrink to the
    number of CVEs left. It is defined here only so that the theorem below can
    say what goes wrong. -/
noncomputable def unpatchedMean {ι : Type*} [DecidableEq ι]
    (T P : Finset ι) (v : ι → Vulnerability) (w : ι → Weight) : ℝ :=
  (∑ i ∈ T \ P, contribution v w i) / (10 * (T \ P).card)

/-- Patch the CVSS 2 finding out of {8, 2} and `unpatchedMean` goes from 0.5
    to 0.8.

    The mean of what remains is higher, because the finding removed was below
    the mean. This is why the book keeps `N` fixed: with `N` renormalised to
    the unpatched count, patching a below-average CVE would *raise* the metric,
    and `Entropy.patch_never_raises`, `Entropy.rawAfter_eq` and the optimal
    patch order (`Patching.top_k_patches_optimal`) would all be false. The
    book's `E_avg` is not this quantity; see
    `Entropy.renormalising_can_raise_entropy` for the same effect on `rawAvg`. -/
theorem unpatchedMean_rises_after_patch :
    unpatchedMean (Finset.univ : Finset (Fin 2)) ∅ ![v8, v2] (fun _ => w1) <
      unpatchedMean (Finset.univ : Finset (Fin 2)) {1} ![v8, v2] (fun _ => w1) := by
  have hsd : (Finset.univ : Finset (Fin 2)) \ {1} = {0} := by decide
  unfold unpatchedMean
  rw [hsd, Finset.sdiff_empty]
  simp [contribution, Fin.sum_univ_two, v8, v2, w1]
  norm_num

/-! ### Adding a CVE to the tracked set: `hk : k ∉ T`

One witness serves all three theorems. Track {8, 2} at full weight, so the mean
is `1/2` and the mean weighted score is `5`, and "add" the CVSS 2 finding again.
It is already tracked, so `insert` changes nothing and the average stays at
`1/2`, while each right-hand side treats it as a new CVE scoring `2 < 5`. -/

private lemma rawAvg_eight_two :
    rawAvg (Finset.univ : Finset (Fin 2)) ![v8, v2] (fun _ => w1) = 1 / 2 := by
  simp [rawAvg, contribution, Fin.sum_univ_two, v8, v2, w1]
  norm_num

private lemma contribution_two : contribution ![v8, v2] (fun _ : Fin 2 => w1) 1 = 2 := by
  simp [contribution, v2, w1]

private lemma insert_tracked :
    insert (1 : Fin 2) (Finset.univ : Finset (Fin 2)) = Finset.univ :=
  Finset.insert_eq_of_mem (Finset.mem_univ _)

/-- `rawAvg_insert` without `hk`: the formula predicts `(2 · 1/2 + 2/10) / 3 = 2/5`
    for an average that is still `1/2`. -/
theorem rawAvg_insert_new_cve_is_load_bearing :
    ¬ ∀ (T : Finset (Fin 2)) (k : Fin 2) (v : Fin 2 → Vulnerability) (w : Fin 2 → Weight),
        rawAvg (insert k T) v w =
          (T.card * rawAvg T v w + contribution v w k / 10) / (T.card + 1) := by
  intro h
  have hbad := h Finset.univ 1 ![v8, v2] (fun _ => w1)
  rw [insert_tracked, rawAvg_eight_two, contribution_two] at hbad
  simp at hbad
  norm_num at hbad

/-- `rawAvg_insert_lt_iff` without `hk`: `2 < 5` holds, and the average does not
    fall. -/
theorem rawAvg_insert_lt_iff_new_cve_is_load_bearing :
    ¬ ∀ (T : Finset (Fin 2)) (k : Fin 2) (v : Fin 2 → Vulnerability) (w : Fin 2 → Weight),
        (rawAvg (insert k T) v w < rawAvg T v w ↔ contribution v w k < 10 * rawAvg T v w) := by
  intro h
  have hbad := h Finset.univ 1 ![v8, v2] (fun _ => w1)
  rw [insert_tracked, rawAvg_eight_two, contribution_two] at hbad
  exact lt_irrefl _ (hbad.mpr (by norm_num))

/-- `rawAvg_insert_eq_iff` without `hk`: the average is unchanged, and `2 ≠ 5`. -/
theorem rawAvg_insert_eq_iff_new_cve_is_load_bearing :
    ¬ ∀ (T : Finset (Fin 2)) (k : Fin 2) (v : Fin 2 → Vulnerability) (w : Fin 2 → Weight),
        (rawAvg (insert k T) v w = rawAvg T v w ↔ contribution v w k = 10 * rawAvg T v w) := by
  intro h
  have hbad := h Finset.univ 1 ![v8, v2] (fun _ => w1)
  rw [insert_tracked, rawAvg_eight_two, contribution_two] at hbad
  norm_num at hbad

/-! ### Theorem B.7.6a: one vulnerability, full weight -/

/-- Drop `hw` from `single_vuln_full_weight`: with weight 1/2 on a CVSS 8
    finding, `E_max = 0.8` and the mean is `0.4`. This refutes the book's
    original B.7.6a. (PR 10's floor and ceiling witnesses have no counterpart:
    `single_vuln_full_weight` is about the unclamped `rawAvg` and has no clamp
    hypotheses.) -/
theorem single_vuln_weight_is_load_bearing :
    ¬ ∀ (v : Unit → Vulnerability) (w : Unit → Weight),
        rawAvg (Finset.univ : Finset Unit) v w =
          E_max (Finset.univ : Finset Unit) ∅ v := by
  intro h
  have hbad := h (fun _ => v8) (fun _ => wHalf)
  rw [E_max_unit] at hbad
  simp [rawAvg, contribution, v8, wHalf] at hbad

/-! ### Theorem B.7.6b: the floor -/

/-- `E_max_ge_E_avg` without its floor. Same shape as
    `max_floor_hypothesis_is_load_bearing`, now on a real vulnerability set. -/
theorem E_max_floor_is_load_bearing :
    ¬ ∀ (T : Finset Unit) (v : Unit → Vulnerability) (w : Unit → Weight),
        E_avg T v w ≤ E_max T ∅ v := by
  intro h
  have hbad := h Finset.univ (fun _ => v0) (fun _ => w1)
  rw [E_max_unit] at hbad
  have h0 : v0.cvss / 10 = 0 := zero_div 10
  simp only [h0] at hbad
  exact absurd (lt_of_lt_of_le (E_avg_pos _ _ _) hbad) (lt_irrefl 0)

/-! ### `E_max` over the unpatched tracked CVEs

One CVE scoring 8 (or 0) on `Unit`, or two on `Fin 2`. -/

private lemma v8_div : v8.cvss / 10 = 4 / 5 := by
  show (8 : ℝ) / 10 = 4 / 5
  norm_num

/-- `E_max_antitone` without `h : P ⊆ Q`. "Patching" in reverse, from all
    patched (`P = {()}`) back to none patched (`Q = ∅`), raises `E_max` from
    `0` to `0.8`. -/
theorem E_max_antitone_subset_is_load_bearing :
    ¬ ∀ (T P Q : Finset Unit) (v : Unit → Vulnerability), E_max T Q v ≤ E_max T P v := by
  intro h
  have hbad := h Finset.univ {()} ∅ (fun _ => v8)
  rw [E_max_unit, E_max_unit_patched, v8_div] at hbad
  norm_num at hbad

/-- `E_max_of_all_patched` without `h : T ⊆ P`. With the CVSS 8 finding not
    patched, `E_max = 0.8`, not `0`. -/
theorem E_max_of_all_patched_subset_is_load_bearing :
    ¬ ∀ (T P : Finset Unit) (v : Unit → Vulnerability), E_max T P v = 0 := by
  intro h
  have hbad := h Finset.univ ∅ (fun _ => v8)
  rw [E_max_unit, v8_div] at hbad
  norm_num at hbad

/-- **`E_max_patch_lt_iff` needs the positive score.** Drop `0 < CVSS_j` from
    the right-hand side and the statement is false: a single CVSS 0 finding is
    the unique worst unpatched CVE, and patching it leaves `E_max` at `0`. -/
theorem E_max_patch_lt_iff_positive_score_is_load_bearing :
    ¬ ∀ (T P : Finset Unit) (j : Unit) (v : Unit → Vulnerability),
        (E_max T (insert j P) v < E_max T P v ↔
          j ∈ T \ P ∧ ∀ i ∈ T \ P, i ≠ j → (v i).cvss < (v j).cvss) := by
  intro h
  have hbad := h Finset.univ ∅ () (fun _ => v0)
  have hins : insert () (∅ : Finset Unit) = {()} := rfl
  rw [hins, E_max_unit, E_max_unit_patched] at hbad
  have hv0 : v0.cvss / 10 = 0 := zero_div 10
  rw [hv0] at hbad
  exact lt_irrefl 0 (hbad.mpr ⟨by simp, fun i _ hi => absurd (Subsingleton.elim i ()) hi⟩)

/-- **`E_max_patch_lt_iff` needs the worst CVE to be unique.** Replace "every
    other unpatched CVE scores strictly below `j`" by "at most `j`" and the
    statement is false: with two CVSS 8 findings, patching one leaves `E_max`
    at `0.8`, because the other still holds the maximum. -/
theorem E_max_patch_lt_iff_unique_worst_is_load_bearing :
    ¬ ∀ (T P : Finset (Fin 2)) (j : Fin 2) (v : Fin 2 → Vulnerability),
        (E_max T (insert j P) v < E_max T P v ↔
          j ∈ T \ P ∧ 0 < (v j).cvss ∧ ∀ i ∈ T \ P, i ≠ j → (v i).cvss ≤ (v j).cvss) := by
  intro h
  have hbad := h Finset.univ ∅ 0 ![v8, v8]
  have hlt := hbad.mpr ⟨by simp, by show (0 : ℝ) < 8; norm_num,
    fun i _ _ => by fin_cases i <;> exact le_refl _⟩
  -- The tie: the patched CVE was not the unique worst, so `E_max` cannot fall.
  rw [E_max_patch_lt_iff] at hlt
  obtain ⟨-, -, hstrict⟩ := hlt
  exact lt_irrefl _ (hstrict 1 (by simp) (by decide))

/-- The positive case of `E_max_patch_lt_iff`, on {8, 2}: patching the unique
    worst CVE, the 8, lowers `E_max`. Without this witness the three results
    above would be consistent with `E_max` never falling at all. -/
theorem patching_the_unique_worst_lowers_E_max :
    E_max (Finset.univ : Finset (Fin 2)) (insert 0 ∅) ![v8, v2] <
      E_max (Finset.univ : Finset (Fin 2)) ∅ ![v8, v2] := by
  refine (E_max_patch_lt_iff _ _ _ _).mpr ⟨by simp, by show (0 : ℝ) < 8; norm_num, ?_⟩
  intro i _ hi
  fin_cases i
  · exact absurd rfl hi
  · show (2 : ℝ) < 8
    norm_num

/-! ### Facts the types do not enforce

Not counterexamples to a theorem. Each is a property a reader would assume and
the definitions do not have. -/

/-- GT-RQ is not invariant under a change of time unit. `μ` and `λ` are rates
    and scale with the clock; `E` does not. The same plant scores above 1 per
    week and below 1/2 per day, so the book's thresholds mean something only
    once a unit is fixed. -/
theorem gt_rq_depends_on_the_time_unit :
    ∃ (μ μ' : RecoveryRate) (cr cr' : CompromiseRate) (bc : BC) (E : Entropy) (c : ℝ),
      0 < c ∧ μ'.val = c * μ.val ∧ cr'.val = c * cr.val ∧
      GT_RQ_node μ cr bc E > 1 ∧ GT_RQ_node μ' cr' bc E < 1 / 2 := by
  refine ⟨⟨2 / 5, by norm_num⟩, ⟨2 / 35, by norm_num⟩, ⟨1 / 10, by norm_num⟩,
    ⟨1 / 70, by norm_num⟩, ⟨0, le_refl _, zero_le_one⟩,
    ⟨1 / 5, by norm_num, by norm_num⟩, 1 / 7, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · unfold GT_RQ_node; norm_num
  · unfold GT_RQ_node; norm_num

/-- `E_max` of a CVSS 10.0 finding is 1, and `Entropy` requires `val < 1`.
    The conservative method cannot feed GT-RQ for the worst score there is. -/
theorem E_max_of_cvss_ten_is_not_an_entropy :
    ¬ ∃ e : Entropy, e.val = E_max (Finset.univ : Finset Unit) ∅ (fun _ => v10) := by
  rintro ⟨e, he⟩
  have h10 : v10.cvss / 10 = 1 := by
    show (10 : ℝ) / 10 = 1
    exact div_self (by norm_num)
  rw [E_max_unit, h10] at he
  exact absurd e.bounded (by rw [he]; exact lt_irrefl 1)

end Review

end GTSMDN.Necessity
