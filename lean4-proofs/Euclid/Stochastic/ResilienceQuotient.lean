/-
  Euclid.Stochastic.ResilienceQuotient

  The resilience quotient — the shared shape of steady-state availability and GT-SMDN's
  GT-RQ. This is where GT-SMDN's quantitative core lands on the Elements: GT-RQ is a
  resilience quotient of a rated system, and its published bounds (GTSMDN Thm B.6.2) are
  re-derived here.
-/
import Euclid.Stochastic.Availability

namespace Euclid.Stochastic

/-- **Definition (Resilience Quotient).** Recovery over total destabilization pressure
    (plus a floor). The shared shape of *both* availability and GT-RQ — they differ only
    in what fills the slots. -/
noncomputable def resilienceQuotient (mu destab floor : ℝ) : ℝ := mu / (destab + floor)

/-- **Availability is a resilience quotient** (destabilization = λ, floor = μ). -/
theorem availability_eq_rq (lam mu : ℝ) :
    availability lam mu = resilienceQuotient mu lam mu := rfl

/-- **Definition (GT-RQ).** GT-SMDN's resilience quotient: destabilization is the
    compromise rate amplified by centrality, `cr·(1+BC)`, and the floor is entropy `E`.
    (The book's `GT_RQ_node = μ/(cr·(1+BC)+E)`.) -/
noncomputable def gtRQ (mu cr bc E : ℝ) : ℝ := resilienceQuotient mu (cr * (1 + bc)) E

/-- **GT-RQ positivity** (GTSMDN Thm B.6.2, grounded on the rated layer). -/
theorem gtRQ_pos (mu cr bc E : ℝ)
    (hmu : 0 < mu) (hcr : 0 < cr) (hbc : 0 ≤ bc) (hE : 0 < E) :
    0 < gtRQ mu cr bc E := by
  unfold gtRQ resilienceQuotient
  apply div_pos hmu
  have h : 0 < cr * (1 + bc) := mul_pos hcr (by linarith)
  linarith

/-- **GT-RQ finiteness**: bounded above by μ/E (GTSMDN Thm B.6.2). -/
theorem gtRQ_finite (mu cr bc E : ℝ)
    (hmu : 0 < mu) (hcr : 0 < cr) (hbc : 0 ≤ bc) (hE : 0 < E) :
    gtRQ mu cr bc E < mu / E := by
  unfold gtRQ resilienceQuotient
  apply div_lt_div_of_pos_left hmu hE
  have h : 0 < cr * (1 + bc) := mul_pos hcr (by linarith)
  linarith

end Euclid.Stochastic
