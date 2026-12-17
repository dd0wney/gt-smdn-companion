/-
  Euclid.BookSM.SteadyState

  Phase 2 of resting GT-SMDN on the Elements — the GT-SMDN four-state semi-Markov
  process, built ON the generic stochastic lens (`Euclid.Stochastic`) through its public
  interface. This file holds the *steady-state core*: the renewal-reward distribution and
  the bridge proving the lens's two-state `availability` is a genuine semi-Markov steady
  state.

  HONESTY (per the semi-Markov dynamics spec):
  • `steadyState` is *defined* as the renewal-reward formula `ν_i·m_i / Σ ν_j·m_j`
    (Howard, *Dynamic Probabilistic Systems*, 1971). The limit theorem — that this formula
    equals the genuine long-run time-average occupancy — is **deferred, not axiomatized**;
    proving it from `Mathlib.Probability` is its own substantial effort.
  • The empirical `P(cascade) ∝ BC` must enter as a **Postulate** when `Embedded.lean` is
    built — never as a Proposition. (Still open; see "deferred" below.)
-/
import Euclid.Stochastic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Euclid.BookSM
open BigOperators Euclid.Stochastic

/-- Def SM.1: the GT-SMDN state space Π. -/
inductive Phase | operational | degraded | compromised | failed
  deriving DecidableEq, Fintype, Repr

/-- Renewal-reward steady state: normalize a weight vector to a distribution. -/
noncomputable def steadyState {σ : Type*} [Fintype σ] (w : σ → ℝ) (i : σ) : ℝ :=
  w i / ∑ j, w j

theorem steadyState_nonneg {σ : Type*} [Fintype σ] {w : σ → ℝ}
    (hw : ∀ i, 0 ≤ w i) (i : σ) : 0 ≤ steadyState w i :=
  div_nonneg (hw i) (Finset.sum_nonneg fun j _ => hw j)

theorem steadyState_sum_eq_one {σ : Type*} [Fintype σ] {w : σ → ℝ}
    (hpos : 0 < ∑ j, w j) : ∑ i, steadyState w i = 1 := by
  unfold steadyState
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul, mul_inv_cancel₀ (ne_of_gt hpos)]

/-- Def SM.5: mean-weighted steady state ν_i·m_i — depends on sojourns only via means. -/
noncomputable def smSteady {σ : Type*} [Fintype σ] (ν m : σ → ℝ) : σ → ℝ :=
  steadyState (fun i => ν i * m i)

/-- Prop SM.2: your lens's `availability λ μ = μ/(λ+μ)` IS the two-state semi-Markov
    steady state (Operational mean sojourn 1/λ, Compromised 1/μ, uniform embedded chain). -/
theorem availability_eq_smSteady (lam mu : ℝ) (hl : 0 < lam) (hm : 0 < mu) :
    availability lam mu = smSteady (fun _ : Fin 2 => 1) ![1 / lam, 1 / mu] 0 := by
  have hlam : lam ≠ 0 := ne_of_gt hl
  have hmu : mu ≠ 0 := ne_of_gt hm
  unfold smSteady steadyState availability
  rw [Fin.sum_univ_two]
  simp only [one_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [div_eq_div_iff (by positivity) (by positivity)]
  field_simp; ring

end Euclid.BookSM
