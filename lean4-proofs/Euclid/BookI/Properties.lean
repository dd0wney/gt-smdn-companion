/-
  Euclid.BookI.Properties

  Prop I.1 — Fundamental Invariant Theorem (the workhorse).
  Prop I.2 — Safety via Invariance (its corollary).
-/
import Euclid.BookI.Basic

namespace Euclid.BookI

variable {σ : Type*} {s : System σ}

/--
**Proposition I.1 (Fundamental Invariant Theorem).**
If `P` is an invariant of `s`, then `P` holds at *every* reachable state.

This is the bridge from a local obligation (`P` survives one step) to a global
guarantee (`P` holds everywhere the system can ever be). The proof is induction
on the reflexive–transitive closure: `P` holds at the start (`refl`), and each
further step preserves it (`tail`).
-/
theorem invariant_holds_reachable {P : σ → Prop}
    (hP : s.Invariant P) {x : σ} (hx : s.Reachable x) : P x := by
  obtain ⟨i, hinit, hchain⟩ := hx
  obtain ⟨hbase, hpres⟩ := hP
  induction hchain with
  | refl => exact hbase i hinit
  | tail _ hbc ih => exact hpres _ _ hbc ih

/--
**Proposition I.2 (Safety via Invariance).**
If "not `Bad`" is an invariant, then `Bad` is never reachable — the system is
*safe* with respect to `Bad`. A direct corollary of Prop I.1: this is *the*
standard technique for proving a safety property (find a strengthening invariant
that excludes the bad set).
-/
theorem safe_of_invariant {Bad : σ → Prop}
    (h : s.Invariant (fun x => ¬ Bad x)) :
    ∀ x, s.Reachable x → ¬ Bad x :=
  fun _ hx => invariant_holds_reachable h hx

end Euclid.BookI
