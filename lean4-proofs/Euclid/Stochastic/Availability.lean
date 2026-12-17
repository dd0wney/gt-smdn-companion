/-
  Euclid.Stochastic.Availability

  Steady-state availability of the two-state compromise(λ)/recovery(μ) process — the
  canonical resilience quantity of a rated system.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Euclid.Stochastic

/-- **Definition (Availability).** Steady-state availability of the two-state Up/Down
    compromise(λ)/recovery(μ) process: the long-run fraction of time the system is Up. -/
noncomputable def availability (lam mu : ℝ) : ℝ := mu / (lam + mu)

/-- Availability is positive. -/
theorem availability_pos (lam mu : ℝ) (hl : 0 < lam) (hm : 0 < mu) :
    0 < availability lam mu := by
  unfold availability; apply div_pos hm; linarith

/-- Availability is below 1 (a system facing compromise is never perfectly available). -/
theorem availability_lt_one (lam mu : ℝ) (hl : 0 < lam) (hm : 0 < mu) :
    availability lam mu < 1 := by
  unfold availability; rw [div_lt_one (by linarith)]; linarith

/-- Resilience rises with the recovery rate μ. -/
theorem availability_mono_mu (lam mu1 mu2 : ℝ) (hl : 0 < lam)
    (h1 : 0 < mu1) (h : mu1 < mu2) :
    availability lam mu1 < availability lam mu2 := by
  unfold availability
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith

/-- Resilience falls as the compromise rate λ rises. -/
theorem availability_anti_lam (lam1 lam2 mu : ℝ) (h0 : 0 ≤ lam1)
    (hm : 0 < mu) (h : lam1 < lam2) :
    availability lam2 mu < availability lam1 mu := by
  unfold availability
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith

end Euclid.Stochastic
