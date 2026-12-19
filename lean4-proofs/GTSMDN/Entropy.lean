/-
  GTSMDN.Entropy
  Entropy definitions and theorems from Appendix B.7

  NOTE: Theorem B.7.6b (max_dominates_avg) is proven below. It needs the
  domain hypothesis `h_max_floor : E_MIN ≤ max_cvss / 10` (the worst
  vulnerability scores at least CVSS 0.1). Without it the inequality fails,
  because with E_MIN = 0.01 > 0 the clamp floor makes it false: for example
  max_cvss = weighted_sum = 0, N = 1 gives 0 ≥ clamp 0 = 0.01.
-/

import GTSMDN.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.NNReal.Basic

namespace GTSMDN.Entropy

open GTSMDN
open Finset

/-! ## Definition B.7.4d: Weighted Average Entropy

CVEs are **indexed by identity** `ι` (a CVE ID), with score and weight as
functions of the index. Indexing matters: summing over a
`Finset (Vulnerability × Weight)` would be wrong, because a set cannot hold two
equal pairs, so distinct CVEs with the same score and weight would be counted
once (`duplicate_scores_counted` below checks this case). -/

variable {ι : Type*}

/-- A CVE's contribution to the weighted sum: `CVSS_i × w_i`. -/
def contribution (v : ι → Vulnerability) (w : ι → Weight) (i : ι) : ℝ :=
  (v i).cvss * (w i).val

theorem contribution_nonneg (v : ι → Vulnerability) (w : ι → Weight) (i : ι) :
    0 ≤ contribution v w i :=
  mul_nonneg (v i).cvss_nonneg (w i).pos.le

theorem contribution_le_cvss (v : ι → Vulnerability) (w : ι → Weight) (i : ι) :
    contribution v w i ≤ (v i).cvss :=
  mul_le_of_le_one_right (v i).cvss_nonneg (w i).bounded

/-- Unclamped weighted average `Σ(CVSS_i × w_i) / (10 × N)`, `N = |T|`.
    For `T = ∅` Lean's total division gives `0`, which the clamp floors. -/
noncomputable def rawAvg (T : Finset ι) (v : ι → Vulnerability) (w : ι → Weight) : ℝ :=
  (∑ i ∈ T, contribution v w i) / (10 * T.card)

/-- Weighted average entropy of the tracked CVEs `T`, clamped to
    `[E_MIN, E_MAX]`. -/
noncomputable def E_avg (T : Finset ι) (v : ι → Vulnerability) (w : ι → Weight) : ℝ :=
  clamp (rawAvg T v w) E_MIN E_MAX

/-! ## Definition B.7.4e: Conservative Maximum Entropy

`E_max` uses the patch representation of Theorem B.7.5a: `T` is the tracked set
fixed at the baseline scan, and `P` is the set of patched CVEs. A patched CVE
stays in `T` and no longer counts towards the maximum. -/

/-- A CVE's CVSS score as a non-negative real. `ℝ≥0` has a least element, `0`,
    so the maximum over an empty set is defined and is `0`. -/
def cvssNN (v : ι → Vulnerability) (i : ι) : NNReal := ⟨(v i).cvss, (v i).cvss_nonneg⟩

/-- Maximum entropy `max(CVSS_i) / 10` over the **unpatched** tracked CVEs `T \ P`,
    **unweighted and unclamped** as the book defines it. A patched CVE counts as
    `0`, so `E_max = 0` when every tracked CVE is patched (`E_max_of_all_patched`),
    and also when nothing is tracked. Before any patch, `P = ∅`.

    It can reach `1` (an unpatched CVSS 10 finding), so it is not itself a valid
    `Entropy`; `maxEntropy` is the clamped version GT-RQ consumes. -/
noncomputable def E_max [DecidableEq ι] (T P : Finset ι) (v : ι → Vulnerability) : ℝ :=
  (↑((T \ P).sup (cvssNN v)) : ℝ) / 10

/-- Every score in `S` is at most the maximum over `S`. -/
private theorem cvss_le_sup (v : ι → Vulnerability) {S : Finset ι} {i : ι} (hi : i ∈ S) :
    (v i).cvss ≤ (↑(S.sup (cvssNN v)) : ℝ) :=
  NNReal.coe_le_coe.mpr (Finset.le_sup (f := cvssNN v) hi)

/-- The weighted sum over `S` is at most `|S|` times the worst raw score in `S`. -/
private theorem sum_contribution_le (S : Finset ι) (v : ι → Vulnerability) (w : ι → Weight) :
    ∑ i ∈ S, contribution v w i ≤ S.card * (↑(S.sup (cvssNN v)) : ℝ) := by
  rw [← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun i hi =>
    (contribution_le_cvss v w i).trans (cvss_le_sup v hi)

/-! ## Theorem B.7.6b: Maximum Dominance -/

/-- Theorem B.7.6b: Maximum dominance principle.

    For any finite set of CVSS scores with weights, the maximum CVSS/10
    is at least as large as the clamped weighted average CVSS/10, provided
    the maximum itself sits at or above the entropy floor E_MIN.

    Formally: if `max_cvss = sup{CVSS_i}` and `avg = Σ(CVSS_i × w_i)/(10N)`,
    then `max_cvss/10 ≥ clamp(avg, E_MIN, E_MAX)`.

    The hypothesis `h_max_floor : E_MIN ≤ max_cvss / 10` is essential: `clamp`
    raises its argument up to `E_MIN = 0.01`, so without a floor on `max_cvss`
    the inequality fails (for example at `max_cvss = weighted_sum = 0`). For
    any real vulnerability this hypothesis holds, since the worst CVSS score is
    at least 0.1.

    The hypotheses `0 < N`, `0 ≤ max_cvss` and `0 ≤ weighted_sum` are not needed.
    At `N = 0` the average is `0` by Lean's total division and the floor
    hypothesis closes the clamp case. -/
theorem max_dominates_avg
    (max_cvss : ℝ)
    (weighted_sum : ℝ)
    (N : ℕ)
    (h_dominates : weighted_sum / N ≤ max_cvss)
    (h_max_floor : E_MIN ≤ max_cvss / 10) :
    max_cvss / 10 ≥ clamp (weighted_sum / (10 * N)) E_MIN E_MAX := by
  -- clamp x lo hi = max lo (min x hi); reduce `max … ≤ max_cvss/10` to two goals.
  rw [ge_iff_le, clamp, max_le_iff]
  refine ⟨h_max_floor, ?_⟩
  -- min (avg) E_MAX ≤ avg ≤ max_cvss/10
  calc min (weighted_sum / (10 * (N : ℝ))) E_MAX
      ≤ weighted_sum / (10 * (N : ℝ)) := min_le_left _ _
    _ = weighted_sum / (N : ℝ) / 10 := by rw [mul_comm (10 : ℝ) (N : ℝ), ← div_div]
    _ ≤ max_cvss / 10 := by gcongr

/-- **Theorem B.7.6b, unclamped form.** Before any patch, the weighted average
    never exceeds the unweighted maximum. No hypotheses: this is the book's
    proof, with `weighted_sum / N ≤ max_cvss` discharged from `w ≤ 1`. At
    `T = ∅` both sides are `0`. `rawAfter_le_E_max` is the same result after
    any patch set. -/
theorem rawAvg_le_E_max [DecidableEq ι] (T : Finset ι)
    (v : ι → Vulnerability) (w : ι → Weight) :
    rawAvg T v w ≤ E_max T ∅ v := by
  have hsum := sum_contribution_le T v w
  have hM : (0 : ℝ) ≤ (↑(T.sup (cvssNN v)) : ℝ) := NNReal.coe_nonneg _
  unfold rawAvg E_max
  rw [Finset.sdiff_empty]
  rcases T.eq_empty_or_nonempty with rfl | hne
  · simp
  · have hN : (0 : ℝ) < T.card := by exact_mod_cast hne.card_pos
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith

/-- **B.7.6b, equality case.** Before any patch, the two methods agree exactly
    when every CVE's weighted score already equals the worst raw score. -/
theorem rawAvg_eq_E_max_iff [DecidableEq ι] (T : Finset ι)
    (v : ι → Vulnerability) (w : ι → Weight) :
    rawAvg T v w = E_max T ∅ v ↔
      ∀ i ∈ T, contribution v w i = (↑(T.sup (cvssNN v)) : ℝ) := by
  rcases T.eq_empty_or_nonempty with rfl | hne
  · simp [rawAvg, E_max]
  have hN : (0 : ℝ) < T.card := by exact_mod_cast hne.card_pos
  have hle : ∀ i ∈ T, contribution v w i ≤ (↑(T.sup (cvssNN v)) : ℝ) := fun i hi =>
    (contribution_le_cvss v w i).trans (cvss_le_sup v hi)
  rw [← Finset.sum_eq_sum_iff_of_le hle, Finset.sum_const, nsmul_eq_mul]
  unfold rawAvg E_max
  rw [Finset.sdiff_empty, div_eq_div_iff (by positivity) (by norm_num)]
  constructor <;> intro h <;> linarith

/-- **`E_max` reaches 1 exactly when an unpatched tracked CVE scores CVSS 10.0.**
    A patched CVSS 10 finding does not count. `E_max` is unclamped, so this value
    is outside the open range an `Entropy` allows
    (`Necessity.E_max_of_cvss_ten_is_not_an_entropy`). GT-RQ takes the clamped
    `maxEntropy`, which caps it at `E_MAX`. -/
theorem E_max_eq_one_iff [DecidableEq ι] (T P : Finset ι) (v : ι → Vulnerability) :
    E_max T P v = 1 ↔ ∃ i ∈ T \ P, (v i).cvss = 10 := by
  unfold E_max
  rw [div_eq_one_iff_eq (by norm_num : (10 : ℝ) ≠ 0)]
  constructor
  · intro h
    rcases (T \ P).eq_empty_or_nonempty with he | hne
    · rw [he, Finset.sup_empty] at h
      exact absurd h (by norm_num)
    obtain ⟨i, hi, hmax⟩ := Finset.exists_mem_eq_sup (T \ P) hne (cvssNN v)
    refine ⟨i, hi, ?_⟩
    rw [hmax] at h
    exact h
  · rintro ⟨i, hi, h10⟩
    have hle : (T \ P).sup (cvssNN v) ≤ (10 : NNReal) :=
      Finset.sup_le fun j _ => NNReal.coe_le_coe.mp (by simpa using (v j).cvss_bounded)
    exact le_antisymm (by exact_mod_cast hle) (h10.symm.le.trans (cvss_le_sup v hi))

/-- Clamping is monotone. -/
theorem clamp_mono {x y lo hi : ℝ} (h : x ≤ y) : clamp x lo hi ≤ clamp y lo hi :=
  max_le_max le_rfl (min_le_min h le_rfl)

/-- Clamping is the identity inside the interval. -/
theorem clamp_eq_self {x lo hi : ℝ} (h₁ : lo ≤ x) (h₂ : x ≤ hi) : clamp x lo hi = x := by
  rw [clamp, min_eq_left h₂, max_eq_right h₁]

/-- **Theorem B.7.6b, as the book states it**: clamped `E_avg` against the
    unclamped `E_max`. The floor hypothesis is needed only because one side is
    clamped and the other is not; see `avgEntropy_le_maxEntropy`. -/
theorem E_max_ge_E_avg [DecidableEq ι] (T : Finset ι)
    (v : ι → Vulnerability) (w : ι → Weight) (h_floor : E_MIN ≤ E_max T ∅ v) :
    E_avg T v w ≤ E_max T ∅ v :=
  max_le h_floor ((min_le_left _ _).trans (rawAvg_le_E_max T v w))

/-! ## Theorem B.7.6a: Method Equivalence for a Single Vulnerability -/

/-- With one tracked CVE, `E_avg` is its clamped weighted score. -/
theorem single_vuln_equivalence (i : ι) (v : ι → Vulnerability) (w : ι → Weight) :
    E_avg {i} v w = clamp ((v i).cvss * (w i).val / 10) E_MIN E_MAX := by
  simp [E_avg, rawAvg, contribution]

/-- With one tracked CVE at full weight, the two methods coincide. -/
theorem single_vuln_full_weight [DecidableEq ι] (i : ι) (v : ι → Vulnerability)
    (w : ι → Weight) (hw : (w i).val = 1) :
    rawAvg {i} v w = E_max {i} ∅ v := by
  simp [rawAvg, E_max, contribution, cvssNN, hw]
  rfl

/-! ## Axiom B.7.1b: Entropy Bounds -/

/-- E_avg is always bounded in [E_MIN, E_MAX] -/
theorem E_avg_bounded (T : Finset ι) (v : ι → Vulnerability) (w : ι → Weight) :
    E_MIN ≤ E_avg T v w ∧ E_avg T v w ≤ E_MAX :=
  clamp_bounds _ E_MIN E_MAX E_MIN_lt_E_MAX.le

/-- E_avg is strictly positive (Axiom: Non-Zero Entropy) -/
theorem E_avg_pos (T : Finset ι) (v : ι → Vulnerability) (w : ι → Weight) :
    0 < E_avg T v w :=
  E_MIN_pos.trans_le (E_avg_bounded T v w).1

/-! ### From CVE data to the `Entropy` that GT-RQ consumes -/

/-- Any clamped score is a valid `Entropy`. -/
noncomputable def clampedEntropy (x : ℝ) : Entropy where
  val := clamp x E_MIN E_MAX
  pos := E_MIN_pos.trans_le (clamp_bounds x _ _ E_MIN_lt_E_MAX.le).1
  bounded := (clamp_bounds x _ _ E_MIN_lt_E_MAX.le).2.trans_lt E_MAX_lt_one

/-- `E_avg` packaged as an `Entropy`. -/
noncomputable def avgEntropy (T : Finset ι) (v : ι → Vulnerability) (w : ι → Weight) :
    Entropy :=
  clampedEntropy (rawAvg T v w)

/-- `E_max` over the unpatched tracked CVEs, clamped and packaged as an
    `Entropy`. When every tracked CVE is patched, `E_max = 0` and the clamp
    returns `E_MIN`. -/
noncomputable def maxEntropy [DecidableEq ι] (T P : Finset ι) (v : ι → Vulnerability) :
    Entropy :=
  clampedEntropy (E_max T P v)

/-- **B.7.6b with both sides clamped needs no floor hypothesis.** -/
theorem avgEntropy_le_maxEntropy [DecidableEq ι] (T : Finset ι)
    (v : ι → Vulnerability) (w : ι → Weight) :
    (avgEntropy T v w).val ≤ (maxEntropy T ∅ v).val :=
  clamp_mono (rawAvg_le_E_max T v w)

/-! ## Theorem B.7.5a: patching under the fixed-`N` tracking convention -/

variable [DecidableEq ι]

/-- Unclamped entropy after patching the CVEs in `P`: patched CVEs contribute
    zero, and `N = |T|` stays at the tracked baseline (Definition B.7.4d). -/
noncomputable def rawAfter (T P : Finset ι) (v : ι → Vulnerability) (w : ι → Weight) : ℝ :=
  (∑ i ∈ T \ P, contribution v w i) / (10 * T.card)

/-- The entropy reduction a patch set delivers: `Σ_{j ∈ P} CVSS_j w_j / (10N)`. -/
noncomputable def reduction (T P : Finset ι) (v : ι → Vulnerability) (w : ι → Weight) : ℝ :=
  (∑ i ∈ P, contribution v w i) / (10 * T.card)

omit [DecidableEq ι] in
theorem reduction_nonneg (T P : Finset ι) (v : ι → Vulnerability) (w : ι → Weight) :
    0 ≤ reduction T P v w :=
  div_nonneg (Finset.sum_nonneg fun i _ => contribution_nonneg v w i) (by positivity)

/-- **Theorem B.7.5a, exact and for any patch set**: `E' = E − Σ_{j∈P} CVSS_j w_j/(10N)`.
    Not an approximation for large `N`. -/
theorem rawAfter_eq (T P : Finset ι) (hP : P ⊆ T) (v : ι → Vulnerability) (w : ι → Weight) :
    rawAfter T P v w = rawAvg T v w - reduction T P v w := by
  unfold rawAfter rawAvg reduction
  rw [← sub_div, ← Finset.sum_sdiff hP, add_sub_cancel_right]

/-- **Theorem B.7.5a as stated**: patching CVE `j` changes entropy by exactly
    `−CVSS_j w_j/(10N)`, when both values lie in the clamping interval. -/
theorem patch_delta_exact (T : Finset ι) (j : ι) (hj : j ∈ T)
    (v : ι → Vulnerability) (w : ι → Weight)
    (h_floor : E_MIN ≤ rawAfter T {j} v w) (h_ceil : rawAvg T v w ≤ E_MAX) :
    clamp (rawAfter T {j} v w) E_MIN E_MAX - E_avg T v w =
      -((v j).cvss * (w j).val) / (10 * T.card) := by
  have heq := rawAfter_eq T {j} (Finset.singleton_subset_iff.mpr hj) v w
  have hred := reduction_nonneg T {j} v w
  rw [E_avg, clamp_eq_self h_floor (by linarith), clamp_eq_self (by linarith) h_ceil, heq]
  simp only [reduction, Finset.sum_singleton, contribution]
  ring

/-- Reductions add over disjoint patch sets. -/
theorem reduction_union (T : Finset ι) {P Q : Finset ι} (h : Disjoint P Q)
    (v : ι → Vulnerability) (w : ι → Weight) :
    reduction T (P ∪ Q) v w = reduction T P v w + reduction T Q v w := by
  unfold reduction
  rw [Finset.sum_union h, add_div]

/-- Clamped or not, patching never raises entropy. -/
theorem patch_never_raises (T P : Finset ι) (hP : P ⊆ T)
    (v : ι → Vulnerability) (w : ι → Weight) :
    clamp (rawAfter T P v w) E_MIN E_MAX ≤ E_avg T v w := by
  refine clamp_mono ?_
  rw [rawAfter_eq T P hP]
  exact sub_le_self _ (reduction_nonneg T P v w)

/-! ## Patching and `E_max`

Same representation as above: `T` stays fixed, and the patch set `P` grows. -/

/-- **B.7.6b at any point of the assessment period.** After any patch set, the
    unclamped average is still at most `E_max` of the CVEs left unpatched. The
    average keeps the baseline `N`, so it can only fall further below. -/
theorem rawAfter_le_E_max (T P : Finset ι) (v : ι → Vulnerability) (w : ι → Weight) :
    rawAfter T P v w ≤ E_max T P v := by
  have hsum := sum_contribution_le (T \ P) v w
  have hM : (0 : ℝ) ≤ (↑((T \ P).sup (cvssNN v)) : ℝ) := NNReal.coe_nonneg _
  have hcard : ((T \ P).card : ℝ) ≤ T.card := by
    exact_mod_cast Finset.card_le_card Finset.sdiff_subset
  have hmul := mul_le_mul_of_nonneg_right hcard hM
  unfold rawAfter E_max
  rcases T.eq_empty_or_nonempty with rfl | hne
  · simp
  · have hN : (0 : ℝ) < T.card := by exact_mod_cast hne.card_pos
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith

/-- When every tracked CVE is patched, `E_max = 0`. -/
theorem E_max_of_all_patched (T P : Finset ι) (v : ι → Vulnerability) (h : T ⊆ P) :
    E_max T P v = 0 := by
  unfold E_max
  rw [Finset.sdiff_eq_empty_iff_subset.mpr h, Finset.sup_empty]
  simp

/-- **Patching never raises `E_max`**, for patch sets that only grow. -/
theorem E_max_antitone (T : Finset ι) {P Q : Finset ι} (h : P ⊆ Q) (v : ι → Vulnerability) :
    E_max T Q v ≤ E_max T P v := by
  unfold E_max
  exact div_le_div_of_nonneg_right
    (NNReal.coe_le_coe.mpr (Finset.sup_mono (Finset.sdiff_subset_sdiff subset_rfl h)))
    (by norm_num)

/-- **One more patch never raises `E_max`.** No hypotheses: patching a CVE that
    is untracked or already patched leaves `E_max` unchanged. -/
theorem E_max_patch_le (T P : Finset ι) (j : ι) (v : ι → Vulnerability) :
    E_max T (insert j P) v ≤ E_max T P v :=
  E_max_antitone T (Finset.subset_insert j P) v

/-- **Patching CVE `j` lowers `E_max` exactly when `j` is the unique worst
    unpatched tracked CVE and its score is positive.**

    The three conditions: `j` is tracked and not yet patched; every other
    unpatched tracked CVE scores strictly below `j`; and `j` scores above 0.
    A tie at the top leaves `E_max` where it was, because the other CVE still
    holds the maximum. The positive score matters only when `j` is the last
    unpatched CVE: a CVSS 0 finding is then the unique worst, `E_max` is
    already `0`, and patching it changes nothing
    (`Necessity.E_max_patch_lt_iff_positive_score_is_load_bearing`).
    When `E_max` falls, the new value is `E_max T (insert j P) v`: the worst
    score among the CVEs still unpatched, or `0` if none is left. -/
theorem E_max_patch_lt_iff (T P : Finset ι) (j : ι) (v : ι → Vulnerability) :
    E_max T (insert j P) v < E_max T P v ↔
      j ∈ T \ P ∧ 0 < (v j).cvss ∧ ∀ i ∈ T \ P, i ≠ j → (v i).cvss < (v j).cvss := by
  unfold E_max
  rw [div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 10), NNReal.coe_lt_coe,
    Finset.sdiff_insert]
  by_cases hj : j ∈ T \ P
  · have hsplit : (T \ P).sup (cvssNN v) = cvssNN v j ⊔ ((T \ P).erase j).sup (cvssNN v) := by
      rw [← Finset.sup_insert, Finset.insert_erase hj]
    rw [hsplit, lt_sup_iff, or_iff_left (lt_irrefl _)]
    have hpos : (0 : ℝ) < (v j).cvss ↔ ⊥ < cvssNN v j := by
      rw [bot_eq_zero', ← NNReal.coe_lt_coe]
      rfl
    by_cases h0 : (0 : ℝ) < (v j).cvss
    · rw [Finset.sup_lt_iff (hpos.mp h0)]
      simp only [Finset.mem_erase, ← NNReal.coe_lt_coe]
      constructor
      · intro h
        exact ⟨hj, h0, fun i hi hne => h i ⟨hne, hi⟩⟩
      · rintro ⟨-, -, h⟩ i ⟨hne, hi⟩
        exact h i hi hne
    · have hz : cvssNN v j = 0 := by
        rw [← NNReal.coe_eq_zero]
        exact le_antisymm (not_lt.mp h0) (v j).cvss_nonneg
      rw [hz]
      simp [h0]
  · rw [Finset.erase_eq_of_notMem hj]
    simp [hj]

/-! ## Adding a CVE to the tracked set

A new baseline scan can add CVEs. `rawAvg` is a mean, so a new CVE pulls it
toward its own score: down if that score is below the mean, whatever it does to
the sum. The threshold is the mean weighted score `Σ CVSS_i w_i / N`, which the
definitions write as `10 * rawAvg T v w`. No `0 < N` hypothesis is needed: at
`T = ∅` Lean's total division gives `rawAvg ∅ = 0`, and both sides of each
`iff` below are then false (or both true) because `contribution ≥ 0`. -/

omit [DecidableEq ι] in
/-- The undivided weighted sum, recovered from the mean. Holds at `T = ∅` too,
    where both sides are `0`. -/
theorem card_mul_rawAvg (T : Finset ι) (v : ι → Vulnerability) (w : ι → Weight) :
    (T.card : ℝ) * rawAvg T v w * 10 = ∑ i ∈ T, contribution v w i := by
  rcases T.eq_empty_or_nonempty with rfl | hne
  · simp
  · have hN : (T.card : ℝ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
    unfold rawAvg
    field_simp

/-- Adding CVE `k` gives the weighted mean of the old average (weight `N`) and the
    new CVE's own score `CVSS_k w_k / 10` (weight 1). -/
theorem rawAvg_insert (T : Finset ι) {k : ι} (hk : k ∉ T)
    (v : ι → Vulnerability) (w : ι → Weight) :
    rawAvg (insert k T) v w =
      (T.card * rawAvg T v w + contribution v w k / 10) / (T.card + 1) := by
  have h : rawAvg (insert k T) v w =
      (∑ i ∈ insert k T, contribution v w i) / (10 * (insert k T).card) := rfl
  rw [h, Finset.sum_insert hk, Finset.card_insert_of_notMem hk, ← card_mul_rawAvg T v w]
  push_cast
  field_simp
  ring

/-- **Adding a CVE lowers the average exactly when its weighted score is below the
    mean weighted score** `Σ CVSS_i w_i / N = 10 · rawAvg`. A baseline that adds
    low-scored CVEs therefore reports a lower average with a sum that did not
    fall, which is why two baselines are compared on the sum as well. -/
theorem rawAvg_insert_lt_iff (T : Finset ι) {k : ι} (hk : k ∉ T)
    (v : ι → Vulnerability) (w : ι → Weight) :
    rawAvg (insert k T) v w < rawAvg T v w ↔ contribution v w k < 10 * rawAvg T v w := by
  rw [rawAvg_insert T hk, div_lt_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-- At the threshold the average does not move. -/
theorem rawAvg_insert_eq_iff (T : Finset ι) {k : ι} (hk : k ∉ T)
    (v : ι → Vulnerability) (w : ι → Weight) :
    rawAvg (insert k T) v w = rawAvg T v w ↔ contribution v w k = 10 * rawAvg T v w := by
  rw [rawAvg_insert T hk, div_eq_iff (by positivity)]
  constructor <;> intro h <;> linarith

/-! ### Why the modelling choices matter (kernel-checked examples) -/

private def vul (x : ℝ) (h₀ : 0 ≤ x) (h₁ : x ≤ 10) : Vulnerability := ⟨x, h₀, h₁⟩

private def fullWeight : Weight := ⟨1, by norm_num, le_rfl⟩

/-- Three CVEs scoring 8, 8 and 2. -/
private def scores : Fin 3 → Vulnerability :=
  ![vul 8 (by norm_num) (by norm_num), vul 8 (by norm_num) (by norm_num),
    vul 2 (by norm_num) (by norm_num)]

/-- **Regression.** CVEs scoring 8, 8, 2 average to `0.6`. The set-of-pairs model
    merged the two 8s and gave `0.5`. -/
theorem duplicate_scores_counted :
    rawAvg Finset.univ scores (fun _ => fullWeight) = 0.6 := by
  simp [rawAvg, contribution, Fin.sum_univ_three, scores, vul, fullWeight]
  norm_num

/-- **Counting by score, not by CVE identifier, changes the result.** Merge the
    two equal rows of {8, 8, 2} and the list reports `0.5`, below the `0.6` of
    `duplicate_scores_counted`. -/
theorem merging_duplicate_rows_lowers_entropy :
    rawAvg (Finset.univ : Finset (Fin 2))
        ![vul 8 (by norm_num) (by norm_num), vul 2 (by norm_num) (by norm_num)]
        (fun _ => fullWeight) <
      rawAvg Finset.univ scores (fun _ => fullWeight) := by
  rw [duplicate_scores_counted]
  simp [rawAvg, contribution, Fin.sum_univ_two, vul, fullWeight]
  norm_num

/-- **Dropping a patched CVE from `N` would be wrong.** If `N` shrank to `N − 1`,
    patching the CVE scoring 2 would *raise* entropy from `0.6` to `0.8`. Fixed
    `N` is what makes `patch_never_raises` true. -/
theorem renormalising_can_raise_entropy :
    rawAvg Finset.univ scores (fun _ => fullWeight) <
      rawAvg ({0, 1} : Finset (Fin 3)) scores (fun _ => fullWeight) := by
  rw [duplicate_scores_counted]
  simp [rawAvg, contribution, scores, vul, fullWeight]
  norm_num

end GTSMDN.Entropy
