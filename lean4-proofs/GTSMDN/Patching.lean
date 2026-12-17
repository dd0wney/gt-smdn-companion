/-
  GTSMDN.Patching
  Theorems on patching effectiveness and GT-RQ improvement
-/

import GTSMDN.Basic
import GTSMDN.Entropy
import GTSMDN.GTRQ
import Mathlib.Data.Real.Basic

namespace GTSMDN.Patching

open GTSMDN
open GTSMDN.Entropy
open GTSMDN.GTRQ

/-! ## Theorem B.7.5a: Entropy-Patching Relationship -/

/-- The patching term `−CVSS_j × w_j / (10N)` is non-positive. That this term *is*
    the change in entropy, exactly and for any `N`, is `Entropy.rawAfter_eq` and
    `Entropy.patch_delta_exact`. -/
theorem patching_reduces_entropy
    (cvss_j : ℝ) (w_j : ℝ) (N : ℕ)
    (h_cvss : 0 ≤ cvss_j)
    (h_w : 0 < w_j) :
    let delta_E := -(cvss_j * w_j) / (10 * N)
    delta_E ≤ 0 := by
  simp only
  apply div_nonpos_of_nonpos_of_nonneg
  · apply neg_nonpos_of_nonneg
    exact mul_nonneg h_cvss (le_of_lt h_w)
  · apply mul_nonneg
    · norm_num
    · exact Nat.cast_nonneg N

/-- Entropy reduction is proportional to vulnerability severity -/
theorem entropy_reduction_proportional
    (cvss_high cvss_low : ℝ) (w : ℝ) (N : ℕ)
    (h_high : cvss_high > cvss_low)
    (h_w : 0 < w)
    (h_N : 0 < N) :
    let delta_high := (cvss_high * w) / (10 * N)
    let delta_low := (cvss_low * w) / (10 * N)
    delta_high > delta_low := by
  simp only
  have h_denom_pos : (0 : ℝ) < 10 * N := by
    apply mul_pos
    · norm_num
    · exact Nat.cast_pos.mpr h_N
  apply div_lt_div_of_pos_right _ h_denom_pos
  have h_mul : cvss_high * w > cvss_low * w := by
    have : cvss_high - cvss_low > 0 := sub_pos.mpr h_high
    have hw : (cvss_high - cvss_low) * w > 0 := mul_pos this h_w
    linarith
  exact h_mul

/-! ## Theorem B.7.5b: GT-RQ Improvement from Patching -/

/-- GT-RQ after patching (reduced entropy) -/
noncomputable def GT_RQ_after_patch (μ : RecoveryRate) (cr : CompromiseRate)
    (bc : BC) (E_before : Entropy) (delta_E : ℝ) : ℝ :=
  μ.val / (cr.val * (1 + bc.val) + (E_before.val + delta_E))

/-- Patching improves GT-RQ (reducing denominator increases quotient) -/
theorem patching_improves_GT_RQ
    (μ : RecoveryRate) (cr : CompromiseRate) (bc : BC) (E : Entropy)
    (delta_E : ℝ)
    (h_delta_neg : delta_E < 0)
    (h_valid : E.val + delta_E > 0) :
    GT_RQ_after_patch μ cr bc E delta_E >
    GT_RQ_node μ cr bc E := by
  unfold GT_RQ_after_patch GT_RQ_node
  apply div_lt_div_of_pos_left μ.pos
  · -- New denominator is positive
    have h1 : cr.val * (1 + bc.val) ≥ 0 := by
      apply mul_nonneg (le_of_lt cr.pos)
      linarith [bc.nonneg]
    linarith
  · -- New denominator is smaller
    have h2 : E.val + delta_E < E.val := by linarith
    linarith

/-- **Theorem B.7.5b, closed form**: the exact gain from an entropy reduction `δ`,
    `ΔGT-RQ = μδ / ((C + E)(C + E − δ))` with `C = cr(1 + BC)`. -/
theorem patch_gain_closed_form
    (μ : RecoveryRate) (cr : CompromiseRate) (bc : BC) (E : Entropy) {δ : ℝ}
    (h_valid : 0 < E.val - δ) :
    GT_RQ_after_patch μ cr bc E (-δ) - GT_RQ_node μ cr bc E =
      μ.val * δ / ((cr.val * (1 + bc.val) + E.val) * (cr.val * (1 + bc.val) + E.val - δ)) := by
  have hC : 0 < cr.val * (1 + bc.val) := mul_pos cr.pos (by linarith [bc.nonneg])
  have h₁ : cr.val * (1 + bc.val) + E.val ≠ 0 := by linarith [E.pos]
  have h₂ : cr.val * (1 + bc.val) + E.val - δ ≠ 0 := by linarith
  have h₃ : cr.val * (1 + bc.val) + (E.val + -δ) = cr.val * (1 + bc.val) + E.val - δ := by ring
  unfold GT_RQ_after_patch GT_RQ_node
  rw [h₃, div_sub_div _ _ h₂ h₁, div_eq_div_iff (mul_ne_zero h₂ h₁) (mul_ne_zero h₁ h₂)]
  ring

/-! ### The E_MIN floor after patching

`patching_improves_GT_RQ` only needs the post-patch denominator to stay positive.
The book's entropy model is stricter: entropy never drops below the irreducible
floor `E_MIN` (`GTSMDN.Entropy`). `patchedEntropy` packages a post-patch value
that respects that floor as a genuine `Entropy`, so post-patch GT-RQ is an
ordinary `GT_RQ_node` and every node-level bound applies to it unchanged. -/

/-- Post-patch entropy as a valid `Entropy`, given the floor `E_MIN ≤ E + ΔE` and
    a non-increasing patch `ΔE ≤ 0`. -/
def patchedEntropy (E : Entropy) (delta_E : ℝ)
    (h_floor : E_MIN ≤ E.val + delta_E) (h_nonpos : delta_E ≤ 0) : Entropy where
  val := E.val + delta_E
  pos := lt_of_lt_of_le E_MIN_pos h_floor
  bounded := by linarith [E.bounded]

theorem GT_RQ_after_patch_eq_node (μ : RecoveryRate) (cr : CompromiseRate) (bc : BC)
    (E : Entropy) (delta_E : ℝ) (h_floor : E_MIN ≤ E.val + delta_E) (h_nonpos : delta_E ≤ 0) :
    GT_RQ_after_patch μ cr bc E delta_E =
      GT_RQ_node μ cr bc (patchedEntropy E delta_E h_floor h_nonpos) :=
  rfl

/-- Patching improves GT-RQ under the book's entropy floor. -/
theorem patching_improves_GT_RQ_floor
    (μ : RecoveryRate) (cr : CompromiseRate) (bc : BC) (E : Entropy)
    (delta_E : ℝ) (h_delta_neg : delta_E < 0) (h_floor : E_MIN ≤ E.val + delta_E) :
    GT_RQ_after_patch μ cr bc E delta_E > GT_RQ_node μ cr bc E :=
  patching_improves_GT_RQ μ cr bc E delta_E h_delta_neg
    (lt_of_lt_of_le E_MIN_pos h_floor)

/-! ### Multi-patch super-additivity

`f(x) = μ / (C + x)` is strictly convex on `C + x > 0`, so two entropy reductions
`δ₁, δ₂ > 0` applied together raise GT-RQ by strictly more than the sum of their
isolated gains. Practically: a marginal-gain ranking computed one CVE at a time
*understates* the value of a patch bundle. -/

/-- Core convexity inequality: for `a > 0` and `d₁, d₂ > 0`,
    `1/a + 1/(a + d₁ + d₂) > 1/(a + d₁) + 1/(a + d₂)`. -/
theorem inv_superadditive {a d₁ d₂ : ℝ} (ha : 0 < a) (h₁ : 0 < d₁) (h₂ : 0 < d₂) :
    1 / (a + d₁) + 1 / (a + d₂) < 1 / a + 1 / (a + d₁ + d₂) := by
  have hb₁ : 0 < a + d₁ := by linarith
  have hb₂ : 0 < a + d₂ := by linarith
  have hb : 0 < a + d₁ + d₂ := by linarith
  rw [div_add_div _ _ hb₁.ne' hb₂.ne', div_add_div _ _ ha.ne' hb.ne',
    div_lt_div_iff₀ (mul_pos hb₁ hb₂) (mul_pos ha hb)]
  nlinarith [mul_pos h₁ h₂, mul_pos (mul_pos h₁ h₂) ha, mul_pos (mul_pos h₁ h₂) h₁,
    mul_pos (mul_pos h₁ h₂) h₂]

/-- **Super-additivity of patch gains.** With `C = cr·(1 + BC)` and post-bundle
    entropy on the floor, patching both vulnerabilities yields a strictly larger
    GT-RQ gain than the sum of the two isolated gains:
    `f(E−δ₁−δ₂) − f(E) > (f(E−δ₁) − f(E)) + (f(E−δ₂) − f(E))`. -/
theorem patch_gain_superadditive
    (μ : RecoveryRate) (cr : CompromiseRate) (bc : BC) (E : Entropy)
    {δ₁ δ₂ : ℝ} (h₁ : 0 < δ₁) (h₂ : 0 < δ₂) (h_floor : E_MIN ≤ E.val - δ₁ - δ₂) :
    GT_RQ_after_patch μ cr bc E (-δ₁ - δ₂) - GT_RQ_node μ cr bc E >
      (GT_RQ_after_patch μ cr bc E (-δ₁) - GT_RQ_node μ cr bc E) +
        (GT_RQ_after_patch μ cr bc E (-δ₂) - GT_RQ_node μ cr bc E) := by
  unfold GT_RQ_after_patch GT_RQ_node
  set C := cr.val * (1 + bc.val)
  have hC : 0 ≤ C := mul_nonneg (le_of_lt cr.pos) (by linarith [bc.nonneg])
  -- a = denominator after the full bundle; every other denominator is a + shift.
  set a := C + (E.val - δ₁ - δ₂) with ha_def
  have ha : 0 < a := by linarith [E_MIN_pos]
  have e12 : C + (E.val + (-δ₁ - δ₂)) = a := by rw [ha_def]; ring
  have e1 : C + (E.val + -δ₁) = a + δ₂ := by rw [ha_def]; ring
  have e2 : C + (E.val + -δ₂) = a + δ₁ := by rw [ha_def]; ring
  have e0 : C + E.val = a + δ₂ + δ₁ := by rw [ha_def]; ring
  rw [e12, e1, e2, e0]
  have key := inv_superadditive ha h₂ h₁
  have hμ := μ.pos
  have := mul_lt_mul_of_pos_left key hμ
  simp only [mul_add, mul_one_div] at this
  linarith

/-! ## Corollary B.7.5c: Optimal Patching Strategy -/

/-- Priority score for patching vulnerability j
    Priority(j) = ΔGT-RQ_j / Cost_j
-/
noncomputable def patch_priority (delta_GT_RQ : ℝ) (cost : ℝ) : ℝ :=
  delta_GT_RQ / cost

/-- Higher severity vulnerabilities should be prioritized
    (assuming equal cost) -/
theorem severity_priority
    (delta_high delta_low cost : ℝ)
    (h_delta : delta_high > delta_low)
    (h_cost : 0 < cost) :
    patch_priority delta_high cost > patch_priority delta_low cost := by
  unfold patch_priority
  exact div_lt_div_of_pos_right h_delta h_cost

/-! ## Which patches to choose -/

/-- Ranking lemma: at equal weight and equal cost, the higher-CVSS patch removes
    at least as much entropy per dollar. This compares two patches; optimality of
    a *selection* is `top_k_patches_optimal`. -/
theorem optimal_patch_order
    (cvss_high cvss_low w : ℝ) (N : ℕ) (cost : ℝ)
    (h_order : cvss_high ≥ cvss_low)
    (h_w : 0 < w)
    (h_cost : 0 < cost) :
    let delta_high := (cvss_high * w) / (10 * N)
    let delta_low := (cvss_low * w) / (10 * N)
    delta_high / cost ≥ delta_low / cost := by
  simp only
  apply div_le_div_of_nonneg_right _ (le_of_lt h_cost)
  apply div_le_div_of_nonneg_right _ (by linarith : (0 : ℝ) ≤ 10 * N)
  exact mul_le_mul_of_nonneg_right h_order (le_of_lt h_w)

/-- GT-RQ after patching the CVEs in `P`, computed from the CVE data itself:
    fixed-`N` entropy, clamped, fed to the node GT-RQ. -/
noncomputable def GT_RQ_patched {ι : Type*} [DecidableEq ι] (T P : Finset ι)
    (v : ι → Vulnerability) (w : ι → Weight)
    (μ : RecoveryRate) (cr : CompromiseRate) (bc : BC) : ℝ :=
  GT_RQ_node μ cr bc (clampedEntropy (rawAfter T P v w))

/-- Whatever removes more weighted score leaves GT-RQ at least as high. -/
theorem GT_RQ_patched_mono {ι : Type*} [DecidableEq ι] {T P Q : Finset ι}
    (hP : P ⊆ T) (hQ : Q ⊆ T) (v : ι → Vulnerability) (w : ι → Weight)
    (μ : RecoveryRate) (cr : CompromiseRate) (bc : BC)
    (h : ∑ i ∈ P, contribution v w i ≤ ∑ i ∈ Q, contribution v w i) :
    GT_RQ_patched T P v w μ cr bc ≤ GT_RQ_patched T Q v w μ cr bc := by
  refine GT_RQ_node_antitone_entropy μ cr bc (clamp_mono ?_)
  rw [rawAfter_eq T P hP, rawAfter_eq T Q hQ]
  exact sub_le_sub_left (div_le_div_of_nonneg_right h (by positivity)) _

/-- Exchange argument: if every chosen element scores at least as high as every
    unchosen one, no set of the same size or smaller has a larger total. -/
theorem sum_le_sum_of_top {ι : Type*} [DecidableEq ι] {T S Q : Finset ι} {c : ι → ℝ}
    (hc : ∀ i, 0 ≤ c i) (hQ : Q ⊆ T) (hcard : Q.card ≤ S.card)
    (htop : ∀ i ∈ S, ∀ j ∈ T, j ∉ S → c j ≤ c i) :
    ∑ i ∈ Q, c i ≤ ∑ i ∈ S, c i := by
  have hcard' : (Q \ S).card ≤ (S \ Q).card := by
    have h₁ := Finset.card_sdiff_add_card_inter Q S
    have h₂ := Finset.card_sdiff_add_card_inter S Q
    rw [Finset.inter_comm] at h₂
    omega
  have key : ∑ i ∈ Q \ S, c i ≤ ∑ i ∈ S \ Q, c i := by
    rcases (S \ Q).eq_empty_or_nonempty with he | hne
    · rw [he, Finset.card_empty, Nat.le_zero, Finset.card_eq_zero] at hcard'
      rw [he, hcard']
    · obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image (S \ Q) c hne
      calc ∑ i ∈ Q \ S, c i ≤ (Q \ S).card • c m :=
            Finset.sum_le_card_nsmul _ _ _ fun j hj =>
              htop m (Finset.mem_sdiff.mp hm).1 j (hQ (Finset.mem_sdiff.mp hj).1)
                (Finset.mem_sdiff.mp hj).2
        _ ≤ (S \ Q).card • c m := nsmul_le_nsmul_left (hc m) hcard'
        _ ≤ ∑ i ∈ S \ Q, c i := Finset.card_nsmul_le_sum _ _ _ hmin
  rw [← Finset.sum_inter_add_sum_diff Q S, ← Finset.sum_inter_add_sum_diff S Q,
    Finset.inter_comm S Q]
  linarith

/-- **Corollary B.7.5c, equal-cost case.** When patches cost the same, so a budget
    is a patch count, patching the CVEs with the largest `CVSS × w` maximises
    GT-RQ over *every* affordable selection. -/
theorem top_k_patches_optimal {ι : Type*} [DecidableEq ι] {T S Q : Finset ι}
    (hS : S ⊆ T) (hQ : Q ⊆ T) (hcard : Q.card ≤ S.card)
    (v : ι → Vulnerability) (w : ι → Weight)
    (htop : ∀ i ∈ S, ∀ j ∈ T, j ∉ S → contribution v w j ≤ contribution v w i)
    (μ : RecoveryRate) (cr : CompromiseRate) (bc : BC) :
    GT_RQ_patched T Q v w μ cr bc ≤ GT_RQ_patched T S v w μ cr bc :=
  GT_RQ_patched_mono hQ hS v w μ cr bc
    (sum_le_sum_of_top (contribution_nonneg v w) hQ hcard htop)

/-- **The equal-cost hypothesis cannot be dropped.** With unequal costs, taking the
    best `ΔGT-RQ / cost` first can lose. Budget 10; patch A removes `0.07` for 6;
    patches B and C each remove `0.055` for 5. A has the best ratio, but buying it
    leaves 4, too little for B or C, while B and C together fit the budget and
    give a strictly higher GT-RQ. (Budgeted patch selection is a knapsack problem.) -/
theorem greedy_by_ratio_not_optimal :
    ∃ (μ : RecoveryRate) (cr : CompromiseRate) (bc : BC) (E : Entropy),
      patch_priority (GT_RQ_after_patch μ cr bc E (-0.055) - GT_RQ_node μ cr bc E) 5 <
        patch_priority (GT_RQ_after_patch μ cr bc E (-0.07) - GT_RQ_node μ cr bc E) 6 ∧
      (6 : ℝ) + 5 > 10 ∧ (5 : ℝ) + 5 ≤ 10 ∧
      GT_RQ_after_patch μ cr bc E (-0.07) <
        GT_RQ_after_patch μ cr bc E (-0.055 - 0.055) := by
  refine ⟨⟨0.15, by norm_num⟩, ⟨0.15, by norm_num⟩, ⟨0, le_rfl, by norm_num⟩,
    ⟨0.5, by norm_num, by norm_num⟩, ?_⟩
  norm_num [patch_priority, GT_RQ_after_patch, GT_RQ_node]

end GTSMDN.Patching
