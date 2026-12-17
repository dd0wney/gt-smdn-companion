/-
  Euclid.BookSM.Sojourn

  Phase 2, Definition SM.4 (abstract sojourn) and Postulate SM.3 (the named Weibull family).

  HONESTY — the layered sojourn. The distribution-free core (steady state, availability, first
  passage) depends on a holding-time law ONLY through its mean `m_i`; this is *why* "arbitrary
  sojourn distributions" costs nothing. So the abstract `Sojourn` carries just a positive mean.
  A concrete *named family* (Weibull) is an **Empirical Postulate**: its shape/scale are
  calibrated to incident dwell-time data (e.g. the 94-day Norsk Hydro dwell). It is
  **non-load-bearing** — no core Proposition depends on the family; it only *supplies* a
  concrete mean. The Weibull mean `η·Γ(1+1/k)` is the one analytic fact we use.
-/
import Euclid.BookSM.StationaryVector          -- availabilityFour (the core the family feeds)
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

namespace Euclid.BookSM
open Real

/-! ## Definition SM.4 — the abstract sojourn (mean is all the core needs) -/

/-- A holding-time law summarized by its (positive) mean. The distribution-free core sees a
    sojourn only through this number. -/
structure Sojourn where
  /-- Mean holding time. -/
  mean : ℝ
  /-- Positive — a state is occupied for a positive expected duration. -/
  mean_pos : 0 < mean

/-! ## Postulate SM.3 — the Weibull family (Empirical, non-load-bearing) -/

/-- **Postulate SM.3 (named family).** A Weibull holding time with shape `k > 0` and scale
    `η > 0` has mean `η·Γ(1 + 1/k)`. The shape/scale are **Empirical** (calibrated to dwell
    data); this only *instances* a `Sojourn`, supplying a concrete mean — no core Proposition
    depends on the choice. -/
noncomputable def weibullSojourn (k η : ℝ) (hk : 0 < k) (hη : 0 < η) : Sojourn where
  mean := η * Real.Gamma (1 + 1 / k)
  mean_pos := by
    have hg : 0 < Real.Gamma (1 + 1 / k) := Real.Gamma_pos_of_pos (by positivity)
    positivity

/-! ## The empirical layer plugs into the distribution-free core through the mean alone -/

/-- **Non-load-bearing, yet usable.** Weibull sojourns yield a positive four-state
    availability: the empirical family reaches the core *only* via the means, so the core's
    own hypotheses (positive means) are all it asks of any sojourn law. -/
theorem weibull_availabilityFour_pos {a b k η : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hk : 0 < k) (hη : 0 < η) :
    0 < availabilityFour a b (fun _ => (weibullSojourn k η hk hη).mean) := by
  have hm : 0 < (weibullSojourn k η hk hη).mean := (weibullSojourn k η hk hη).mean_pos
  exact availabilityFour_pos ha hb hm hm hm

end Euclid.BookSM
