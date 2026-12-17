/-
  Euclid.Stochastic.Basic

  The stochastic lens — rated transitions over a Book I `System`.
  A cross-cutting enrichment (like the security lens of Book II): it refines a
  transition from a mere *possibility* into a *propensity* (a rate), the substrate the
  quantitative core of GT-SMDN rests on.
-/
import Euclid.BookI
import Mathlib.Data.Real.Basic

namespace Euclid.Stochastic

open Euclid.BookI

/--
**Definition (Rated System).**
A Book I `System` enriched with a transition rate. `rate x y` is the propensity of the
transition `x → y`; the `refines` law ties it to Book I — a transition is *possible*
(`step`) exactly when its rate is positive. The lens attaches to the Laws rather than
replacing them.
-/
structure RatedSystem (σ : Type*) where
  /-- The underlying Book I system. -/
  toSystem : System σ
  /-- The transition rate. -/
  rate : σ → σ → ℝ
  /-- Rates are nonnegative. -/
  rate_nonneg : ∀ x y, 0 ≤ rate x y
  /-- Possibility (`step`) is exactly positive propensity. -/
  refines : ∀ x y, toSystem.step x y ↔ 0 < rate x y

end Euclid.Stochastic
