/-
  Euclid.BookI.Asymmetry

  Prop I.3 — The Asymmetry Duality.

  An early draft listed the attacker/defender asymmetry as a postulate
  (something assumed). Under formalization it is no postulate at all: it is the
  exact logical dual `¬(∀ safe) ↔ (∃ unsafe)`. We therefore *derive* it. This is
  the Euclidean dividend — a "principle" demoted to a free consequence, keeping
  the genuine axiom budget small.
-/
import Euclid.BookI.Basic
import Mathlib.Tactic

namespace Euclid.BookI

variable {σ : Type*} (s : System σ)

/--
**Proposition I.3 (The Asymmetry Duality).**
For any predicate `Bad`, the defender's claim "no reachable state is `Bad`"
*fails* exactly when the attacker's claim "some reachable state is `Bad`"
*holds*. One existential reachable `Bad` state breaks a universal safety claim:
the defender must close every path; the attacker needs one.
-/
theorem attacker_defender_dual (Bad : σ → Prop) :
    (¬ ∀ x, s.Reachable x → ¬ Bad x) ↔ (∃ x, s.Reachable x ∧ Bad x) := by
  constructor
  · -- Defender fails ⟹ attacker has a witness (classical ¬∀ ⟹ ∃).
    intro hfail
    by_contra hno
    push Not at hno
    exact hfail hno
  · -- One attacker witness ⟹ the universal safety claim cannot hold.
    rintro ⟨x, hx, hbad⟩ hsafe
    exact hsafe x hx hbad

end Euclid.BookI
