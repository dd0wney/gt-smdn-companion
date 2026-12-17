/-
  GTSMDN.Entropy
  Entropy definitions and theorems from Appendix B.7

  NOTE: Theorem B.7.6b (max_dominates_avg) is now proven, not axiomatized.
  The original axiom was unsound: with E_MIN = 0.01 > 0, the clamp floor made
  the inequality false (e.g. max_cvss = weighted_sum = 0, N = 1 gives
  0 ≥ clamp 0 = 0.01). The corrected statement adds the domain hypothesis
  `h_max_floor : E_MIN ≤ max_cvss / 10` (the worst vulnerability scores at
  least CVSS 0.1), under which the result holds and is proven below.
-/

import GTSMDN.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Basic

namespace GTSMDN.Entropy

open GTSMDN
open Finset

/-! ## Definition B.7.4d: Weighted Average Entropy

CVEs are **indexed by identity** `ι` (a CVE ID), with score and weight as
functions of the index. Indexing matters: an earlier version summed over a
`Finset (Vulnerability × Weight)`, and a set cannot hold two equal pairs, so
distinct CVEs with the same score and weight were silently counted once
(`duplicate_scores_counted` below is the regression test). -/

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

/-! ## Definition B.7.4e: Conservative Maximum Entropy -/

/-- Maximum entropy `max(CVSS_i) / 10`, **unweighted and unclamped** as the book
    defines it. It can reach `1` (a CVSS 10 finding), so it is not itself a valid
    `Entropy`; `maxEntropy` is the clamped version GT-RQ consumes. -/
noncomputable def E_max (T : Finset ι) (hne : T.Nonempty) (v : ι → Vulnerability) : ℝ :=
  T.sup' hne (fun i => (v i).cvss) / 10

/-! ## Theorem B.7.6b: Maximum Dominance -/

/-- Theorem B.7.6b: Maximum dominance principle.

    For any finite set of CVSS scores with weights, the maximum CVSS/10
    is at least as large as the clamped weighted average CVSS/10, provided
    the maximum itself sits at or above the entropy floor E_MIN.

    Formally: if `max_cvss = sup{CVSS_i}` and `avg = Σ(CVSS_i × w_i)/(10N)`,
    then `max_cvss/10 ≥ clamp(avg, E_MIN, E_MAX)`.

    The hypothesis `h_max_floor : E_MIN ≤ max_cvss / 10` is essential: `clamp`
    raises its argument up to `E_MIN = 0.01`, so without a floor on `max_cvss`
    the inequality fails (the original axiom omitted this and was unsound). For
    any real vulnerability this hypothesis holds, since the worst CVSS score is
    at least 0.1.

    Strengthened 2026-06-10 (proof-search drop-hyp, compiler-verified): the
    hypotheses `0 < N`, `0 ≤ max_cvss`, and `0 ≤ weighted_sum` are not needed.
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

/-- **Theorem B.7.6b, unclamped form.** The weighted average never exceeds the
    unweighted maximum. No hypotheses: this is the book's proof, with
    `weighted_sum / N ≤ max_cvss` discharged from `w ≤ 1`. -/
theorem rawAvg_le_E_max (T : Finset ι) (hne : T.Nonempty)
    (v : ι → Vulnerability) (w : ι → Weight) :
    rawAvg T v w ≤ E_max T hne v := by
  have hN : (0 : ℝ) < T.card := by exact_mod_cast hne.card_pos
  have hsum : ∑ i ∈ T, contribution v w i ≤ T.card * T.sup' hne (fun i => (v i).cvss) := by
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun i hi =>
      (contribution_le_cvss v w i).trans (Finset.le_sup' (fun i => (v i).cvss) hi)
  unfold rawAvg E_max
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- **B.7.6b, equality case.** The two methods agree exactly when every CVE's
    weighted score already equals the worst raw score. -/
theorem rawAvg_eq_E_max_iff (T : Finset ι) (hne : T.Nonempty)
    (v : ι → Vulnerability) (w : ι → Weight) :
    rawAvg T v w = E_max T hne v ↔
      ∀ i ∈ T, contribution v w i = T.sup' hne (fun i => (v i).cvss) := by
  have hN : (0 : ℝ) < T.card := by exact_mod_cast hne.card_pos
  have hle : ∀ i ∈ T, contribution v w i ≤ T.sup' hne (fun i => (v i).cvss) := fun i hi =>
    (contribution_le_cvss v w i).trans (Finset.le_sup' (fun i => (v i).cvss) hi)
  rw [← Finset.sum_eq_sum_iff_of_le hle, Finset.sum_const, nsmul_eq_mul]
  unfold rawAvg E_max
  rw [div_eq_div_iff (by positivity) (by norm_num)]
  constructor <;> intro h <;> linarith

/-- Clamping is monotone. -/
theorem clamp_mono {x y lo hi : ℝ} (h : x ≤ y) : clamp x lo hi ≤ clamp y lo hi :=
  max_le_max le_rfl (min_le_min h le_rfl)

/-- Clamping is the identity inside the interval. -/
theorem clamp_eq_self {x lo hi : ℝ} (h₁ : lo ≤ x) (h₂ : x ≤ hi) : clamp x lo hi = x := by
  rw [clamp, min_eq_left h₂, max_eq_right h₁]

/-- **Theorem B.7.6b, as the book states it**: clamped `E_avg` against the
    unclamped `E_max`. The floor hypothesis is needed only because one side is
    clamped and the other is not; see `avgEntropy_le_maxEntropy`. -/
theorem E_max_ge_E_avg (T : Finset ι) (hne : T.Nonempty)
    (v : ι → Vulnerability) (w : ι → Weight) (h_floor : E_MIN ≤ E_max T hne v) :
    E_avg T v w ≤ E_max T hne v :=
  max_le h_floor ((min_le_left _ _).trans (rawAvg_le_E_max T hne v w))

/-! ## Theorem B.7.6a: Method Equivalence for a Single Vulnerability -/

/-- With one tracked CVE, `E_avg` is its clamped weighted score. -/
theorem single_vuln_equivalence (i : ι) (v : ι → Vulnerability) (w : ι → Weight) :
    E_avg {i} v w = clamp ((v i).cvss * (w i).val / 10) E_MIN E_MAX := by
  simp [E_avg, rawAvg, contribution]

/-- With one tracked CVE at full weight, the two methods coincide. -/
theorem single_vuln_full_weight (i : ι) (v : ι → Vulnerability) (w : ι → Weight)
    (hw : (w i).val = 1) :
    rawAvg {i} v w = E_max {i} (Finset.singleton_nonempty i) v := by
  simp [rawAvg, E_max, contribution, hw]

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

/-- `E_max` clamped and packaged as an `Entropy`. -/
noncomputable def maxEntropy (T : Finset ι) (hne : T.Nonempty) (v : ι → Vulnerability) :
    Entropy :=
  clampedEntropy (E_max T hne v)

/-- **B.7.6b with both sides clamped needs no floor hypothesis.** -/
theorem avgEntropy_le_maxEntropy (T : Finset ι) (hne : T.Nonempty)
    (v : ι → Vulnerability) (w : ι → Weight) :
    (avgEntropy T v w).val ≤ (maxEntropy T hne v).val :=
  clamp_mono (rawAvg_le_E_max T hne v w)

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
