/-
  Euclid.BookSM.StationaryVector

  Phase 2, the linear-algebra core (spec Section 5–6, Prop SM.1 / SM.2 / SM.3): the embedded
  jump chain's stationary vector `ν`, and the four-state availability it induces.

  HONESTY — the availability/reliability split. Postulate SM.1 makes `Failed` ABSORBING, and
  an absorbing chain's only stationary distribution is `δ_Failed` ("everything eventually
  fails"). Steady-state *availability* therefore is NOT read off the absorbing chain — it is
  the stationary occupancy of the **failure-free recovery chain**: the recurrent class
  {O, D, C} where, conditioned on not failing, `C` recovers to `D`. This is the standard
  availability(repairable, recurrent) vs. reliability(absorbing, first-passage) dichotomy:
  the same graph answers two questions. First passage to `Failed` lives in `FirstPassage` /
  `Fundamental`; the recurrent chain lives here.

  Index: `0 = Operational, 1 = Degraded, 2 = Compromised`. Parameters: `a = P(D→O)` (recover
  at D), `b = P(D→C)` (compromise at D), with `a + b = 1`.

  Mathlib gives the stochastic-matrix vocabulary (`rowStochastic`) but no stationary-existence
  theorem, so — exactly as `steadyState` is the Howard formula rather than a limit theorem —
  we EXHIBIT `ν` and verify `ν ᵥ* P = ν` by computation.
-/
import Euclid.BookSM.SteadyState              -- smSteady, steadyState
import Euclid.Stochastic                       -- availability, resilienceQuotient, lens theorems
import Mathlib.LinearAlgebra.Matrix.Stochastic -- rowStochastic
import Mathlib.LinearAlgebra.Matrix.Notation   -- !![ ; ] notation, vecMul on cons

namespace Euclid.BookSM
open Euclid.Stochastic Matrix BigOperators

/-! ## The recoverable embedded chain and its stationary vector -/

/-- The embedded jump chain of the recurrent class {O, D, C} (failure-free recovery chain).
    Rows: O→D w.p. 1; D→O w.p. `a`, D→C w.p. `b`; C→D w.p. 1. -/
def embeddedP (a b : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 1, 0;
     a, 0, b;
     0, 1, 0]

/-- The stationary vector of `embeddedP`: `ν = (a/2, 1/2, b/2)`. (Degraded carries 1/2 — every
    up-state excursion passes through it; O and C split the rest by the D-branch odds `a : b`.) -/
noncomputable def nu (a b : ℝ) : Fin 3 → ℝ := ![a / 2, 1 / 2, b / 2]

/-- `ν` is nonnegative. -/
theorem nu_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (i : Fin 3) : 0 ≤ nu a b i := by
  fin_cases i <;> simp [nu] <;> linarith

/-- `ν` is a probability distribution: it sums to 1. -/
theorem nu_sum_one {a b : ℝ} (hab : a + b = 1) : ∑ i, nu a b i = 1 := by
  simp [nu, Fin.sum_univ_three]; linarith

/-- **`embeddedP` is row-stochastic** (each row a probability distribution over next states). -/
theorem embeddedP_mem_rowStochastic {a b : ℝ} (hab : a + b = 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    embeddedP a b ∈ rowStochastic ℝ (Fin 3) := by
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun i j => ?_, fun i => ?_⟩ <;> fin_cases i <;>
    simp [embeddedP, Fin.sum_univ_three] <;> first | linarith | fin_cases j <;> simp <;> linarith

/-- **`ν` is stationary: `ν ᵥ* P = ν`.** The spec's Prop SM.1 input — the embedded chain's
    stationary distribution — exhibited and verified, not assumed via Perron–Frobenius. -/
theorem nu_stationary {a b : ℝ} (hab : a + b = 1) :
    (nu a b) ᵥ* (embeddedP a b) = nu a b := by
  funext j
  fin_cases j <;>
    simp [nu, embeddedP, Matrix.vecMul, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] <;>
    linarith

/-- **`ν` is the UNIQUE stationary distribution** — the rigor upgrade that makes ν *the*
    steady state, not merely *a* fixed point. Any probability vector fixed by `P` equals ν.
    No Perron–Frobenius needed: the chain's structure forces it algebraically (the fixed-point
    equations pin `w 0 = a·w 1`, `w 2 = b·w 1`, and normalization then fixes `w 1 = 1/2`).

    The genuine *time-average* limit (that long-run occupancy converges to ν) is the classical
    ergodic / key-renewal theorem (Howard 1971); Mathlib lacks the renewal-theory substrate to
    re-derive it, so it is cited, not claimed here. Uniqueness is the provable core. -/
theorem nu_unique {a b : ℝ} (hab : a + b = 1) {w : Fin 3 → ℝ}
    (hstat : w ᵥ* embeddedP a b = w) (hsum : ∑ i, w i = 1) : w = nu a b := by
  have h0 := congrFun hstat 0
  have h2 := congrFun hstat 2
  simp only [Matrix.vecMul, dotProduct, embeddedP, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Matrix.of_apply, mul_zero,
    zero_add, add_zero] at h0 h2
  rw [Fin.sum_univ_three] at hsum
  -- h0 : w 1 * a = w 0,  h2 : w 1 * b = w 2,  hsum : w 0 + w 1 + w 2 = 1
  have hw1 : w 1 = 1 / 2 := by linear_combination (h0 + h2 + hsum) / 2 - w 1 / 2 * hab
  funext i
  fin_cases i
  · show w 0 = a / 2; linear_combination -h0 + a * hw1
  · show w 1 = 1 / 2; exact hw1
  · show w 2 = b / 2; linear_combination -h2 + b * hw1

/-! ## Four-state availability = the lens's `availability` of effective parameters -/

/-- **Long-run availability** of the four-state process: the time-stationary occupancy of
    `Operational`, `π_O = (ν·m)_O / Σ(ν·m)`, with mean sojourns `m`. -/
noncomputable def availabilityFour (a b : ℝ) (m : Fin 3 → ℝ) : ℝ := smSteady (nu a b) m 0

/-- **The collapse (Prop SM.2).** Four-state availability is the *two-state* lens availability
    of effective parameters: recovery weight `a·m_O` over destabilization `m_D + b·m_C`. So
    every two-state lens theorem ports up the state dimension by specialization. -/
theorem availabilityFour_eq (a b : ℝ) (m : Fin 3 → ℝ) :
    availabilityFour a b m = availability (m 1 + b * m 2) (a * m 0) := by
  have hnum : nu a b 0 * m 0 = (1 / 2) * (a * m 0) := by simp [nu]; ring
  have hden : (∑ j, nu a b j * m j) = (1 / 2) * (a * m 0 + m 1 + b * m 2) := by
    rw [Fin.sum_univ_three]; simp [nu]; ring
  rw [availabilityFour, smSteady, steadyState, hnum, hden,
    mul_div_mul_left _ _ (by norm_num : (1 : ℝ) / 2 ≠ 0), availability]
  congr 1; ring

/-- **GT-RQ shape (Prop SM.2).** Four-state availability has the `resilienceQuotient` form —
    the same shape as GT-RQ, generalizing the two-state `availability_eq_rq` to four states. -/
theorem availabilityFour_eq_rq (a b : ℝ) (m : Fin 3 → ℝ) :
    availabilityFour a b m = resilienceQuotient (a * m 0) (m 1 + b * m 2) (a * m 0) := by
  rw [availabilityFour_eq, availability_eq_rq]

/-- Availability is a genuine probability: strictly between 0 and 1, given positive recovery,
    compromise, and mean sojourns. -/
theorem availabilityFour_pos {a b : ℝ} {m : Fin 3 → ℝ}
    (ha : 0 < a) (hb : 0 < b) (h0 : 0 < m 0) (h1 : 0 < m 1) (h2 : 0 < m 2) :
    0 < availabilityFour a b m := by
  rw [availabilityFour_eq]
  exact availability_pos _ _ (by nlinarith) (by positivity)

theorem availabilityFour_lt_one {a b : ℝ} {m : Fin 3 → ℝ}
    (ha : 0 < a) (hb : 0 < b) (h0 : 0 < m 0) (h1 : 0 < m 1) (h2 : 0 < m 2) :
    availabilityFour a b m < 1 := by
  rw [availabilityFour_eq]
  exact availability_lt_one _ _ (by nlinarith) (by positivity)

/-! ## Monotonicities (Prop SM.3) — the resilience story at four states -/

/-- **More compromise at D ⇒ lower availability.** Raising the compromise branch `b` (with `m`
    fixed) raises effective destabilization `m_D + b·m_C`, so availability falls — the
    four-state face of `availability_anti_lam`, and the steady-state companion of
    `gtRQ_antitone_bc` / `mttf_antitone_bc`. -/
theorem availabilityFour_anti_compromise {a b₁ b₂ : ℝ} {m : Fin 3 → ℝ}
    (ha : 0 < a) (hb1 : 0 ≤ b₁) (h0 : 0 < m 0) (h1 : 0 < m 1) (h2 : 0 < m 2) (h : b₁ < b₂) :
    availabilityFour a b₂ m < availabilityFour a b₁ m := by
  rw [availabilityFour_eq, availabilityFour_eq]
  exact availability_anti_lam _ _ _ (by nlinarith) (by positivity) (by nlinarith)

end Euclid.BookSM
