/-
  Euclid.BookSM.Fundamental

  Phase 2, the recovery-inclusive first passage (spec Section 7, Prop SM.4): mean time to
  failure when the recovery edges are in play. This is the *reliability* counterpart to the
  *availability* of `StationaryVector` — here `Failed` IS absorbing (Postulate SM.1), and we
  compute the mean time to absorption.

  METHOD (honest). The mean-time-to-failure vector `t` is the solution of the fundamental
  linear system `(I − Q) t = 1`, where `Q` is the transient sub-stochastic matrix over
  {O, D, C}. Written componentwise it is the first-passage recurrence

      t_O = m_O + t_D
      t_D = m_D + a·t_O + b·t_C            (a = P(D→O), b = P(D→C), a+b=1)
      t_C = m_C + d·t_D                    (d = P(C→D), e = P(C→F), d+e=1; C→F absorbs)

  Rather than invert a symbolic 3×3 matrix, we EXHIBIT the closed-form solution (Gaussian
  elimination done on paper) and verify it solves the recurrence — the same content as
  `(I − Q)⁻¹·1`, machine-checked. Finiteness needs `b·e > 0`: the compromise path D→C→F must
  have positive probability, i.e. failure must actually be reachable (else MTTF is infinite).
-/
import Euclid.BookSM.FirstPassage   -- the birth-only MTTF this generalizes (Phase, health)
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Field.Basic

namespace Euclid.BookSM

/-! ## The closed-form first-passage times (solution of `(I − Q) t = 1`) -/

/-- Mean time to failure from `Degraded`. The pivot of the linear solve: `b·e` (the product
    of the two compromise probabilities on the D→C→F path) is the denominator — failure-
    reachability made quantitative. -/
noncomputable def mttfD (a b e mO mD mC : ℝ) : ℝ := (mD + a * mO + b * mC) / (b * e)

/-- Mean time to failure from `Operational` (one forced hop O→D, then `mttfD`). -/
noncomputable def mttfO (a b e mO mD mC : ℝ) : ℝ := mO + mttfD a b e mO mD mC

/-- Mean time to failure from `Compromised` (recover to D w.p. `d`, else absorb). -/
noncomputable def mttfC (a b d e mO mD mC : ℝ) : ℝ := mC + d * mttfD a b e mO mD mC

/-! ## The solution satisfies the fundamental recurrence -/

/-- **The fundamental equation at `D`** — the one cross-coupled row of `(I − Q) t = 1`,
    verified for the closed form. (`O` and `C` hold by definition.) -/
theorem mttfD_recurrence (a b d e mO mD mC : ℝ) (hab : a + b = 1) (hde : d + e = 1)
    (hb : b ≠ 0) (he : e ≠ 0) :
    mttfD a b e mO mD mC
      = mD + a * mttfO a b e mO mD mC + b * mttfC a b d e mO mD mC := by
  have ha : a = 1 - b := by linarith
  have hd : d = 1 - e := by linarith
  simp only [mttfO, mttfC, mttfD, ha, hd]
  field_simp
  ring

/-- The forced first hop: `t_O = m_O + t_D` (holds definitionally). -/
theorem mttfO_recurrence (a b e mO mD mC : ℝ) :
    mttfO a b e mO mD mC = mO + mttfD a b e mO mD mC := rfl

/-- Recovery branch at `C`: `t_C = m_C + d·t_D` (holds definitionally). -/
theorem mttfC_recurrence (a b d e mO mD mC : ℝ) :
    mttfC a b d e mO mD mC = mC + d * mttfD a b e mO mD mC := rfl

/-! ## Finiteness and positivity -/

/-- The `D`-numerator is positive (recovery, compromise, and sojourns all nonneg/pos). -/
theorem mttfD_num_pos {a b mO mD mC : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hmO : 0 < mO) (hmD : 0 < mD) (hmC : 0 < mC) : 0 < mD + a * mO + b * mC := by
  nlinarith [mul_nonneg ha (le_of_lt hmO), mul_pos hb hmC]

/-- **MTTF from `D` is finite and positive** — finite precisely because `b·e > 0` (failure is
    reachable). -/
theorem mttfD_pos {a b e mO mD mC : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (he : 0 < e)
    (hmO : 0 < mO) (hmD : 0 < mD) (hmC : 0 < mC) : 0 < mttfD a b e mO mD mC :=
  div_pos (mttfD_num_pos ha hb hmO hmD hmC) (mul_pos hb he)

theorem mttfO_pos {a b e mO mD mC : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (he : 0 < e)
    (hmO : 0 < mO) (hmD : 0 < mD) (hmC : 0 < mC) : 0 < mttfO a b e mO mD mC := by
  unfold mttfO
  have := mttfD_pos ha hb he hmO hmD hmC
  linarith

/-! ## Monotonicity — the resilience story, recovery-inclusive

`mttfO_anti_fail` is the temporal face of resilience falling with centrality: a more central
node compromises harder, raising the fail-branch probability `e` (Postulate SM.2's direction),
so it reaches `Failed` sooner. Compare `FirstPassage.mttf_antitone_bc` and
`StationaryVector.availabilityFour_anti_compromise`. -/

/-- **Stronger recovery delays failure.** Raising the D→O recovery probability `a` lengthens
    MTTF from `O`. -/
theorem mttfO_mono_recovery {a₁ a₂ b e mO mD mC : ℝ} (hb : 0 < b) (he : 0 < e) (hmO : 0 < mO)
    (h : a₁ < a₂) : mttfO a₁ b e mO mD mC < mttfO a₂ b e mO mD mC := by
  -- `gcongr` strips `mO +`, reduces to the numerator `a₁·mO < a₂·mO`, and discharges it
  -- (from `h`, `hmO`) along with the positive denominator `b·e`.
  unfold mttfO mttfD
  gcongr

/-- **A higher fail-probability shortens MTTF** (more central ⇒ fails sooner). Raising the
    C→F probability `e` shrinks MTTF from `O`. -/
theorem mttfO_anti_fail {a b e₁ e₂ mO mD mC : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (he₁ : 0 < e₁) (hmO : 0 < mO) (hmD : 0 < mD) (hmC : 0 < mC) (h : e₁ < e₂) :
    mttfO a b e₂ mO mD mC < mttfO a b e₁ mO mD mC := by
  unfold mttfO mttfD
  have hnum : 0 < mD + a * mO + b * mC := mttfD_num_pos ha hb hmO hmD hmC
  have hlt : b * e₁ < b * e₂ := by nlinarith
  have := div_lt_div_of_pos_left hnum (by positivity : 0 < b * e₁) hlt
  linarith

end Euclid.BookSM
