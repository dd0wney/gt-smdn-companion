/-
  Euclid.BookI.Trust

  Prop I.4 — Non-transitivity of Trust (Common Notion 1).

  Trust does not compose for free. We exhibit a concrete three-principal
  counter-model: `A` trusts `B`, `B` trusts `C`, yet `A` does not trust `C`.
  A single witness refutes the universal "trust is transitive", in the spirit of
  Euclid's witness/impossibility propositions.
-/
import Mathlib.Data.Fin.Basic

namespace Euclid.BookI

/-- A decidable trust relation over three principals `0, 1, 2`.
    Only `0 ▸ 1` and `1 ▸ 2` hold. Phrased with `==` so the kernel reduces it
    cleanly under `decide`. -/
def trustsB (a b : Fin 3) : Bool :=
  (a == 0 && b == 1) || (a == 1 && b == 2)

/-- **Definition.** Principal `a` trusts principal `b`. `abbrev` (not `def`) so
    typeclass search sees through to the decidable `Bool` equality. -/
abbrev Trusts (a b : Fin 3) : Prop := trustsB a b = true

/--
**Proposition I.4 (Non-transitivity of Trust — Common Notion 1).**
There is a trust relation that is *not* transitive: `0 ▸ 1` and `1 ▸ 2` hold,
but `0 ▸ 2` does not. Hence transitive trust must be *established by an explicit
rule*, never assumed.
-/
theorem trust_not_transitive :
    ¬ ∀ a b c : Fin 3, Trusts a b → Trusts b c → Trusts a c := by
  intro htrans
  -- Instantiate at the chain 0 ▸ 1 ▸ 2; the two premises hold by computation.
  have h02 : Trusts 0 2 := htrans 0 1 2 (by decide) (by decide)
  -- …but `0 ▸ 2` reduces to `false = true`, a contradiction.
  exact absurd h02 (by decide)

end Euclid.BookI
