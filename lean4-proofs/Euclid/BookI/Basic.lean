/-
  Euclid.BookI.Basic

  Book I — Systems, State & Properties.
  The foundational substrate: the *definitions* every later proposition (and
  every later Book) is built over. Nothing here asserts anything contingent;
  these are the "points and lines" of the digital Elements.
-/
import Mathlib.Logic.Relation

namespace Euclid.BookI

/--
**Definition 1 (System).**
A *system* over a state type `σ` is an initial-state predicate together with a
transition relation. `init x` says `x` is a legitimate starting configuration;
`step x y` says the system may move from `x` to `y` in one action.

This is the formal counterpart of "a bounded collection of components that
transforms inputs into outputs" — stripped to its irreducible core, a system is
*where it may start* and *how it may move*.
-/
structure System (σ : Type*) where
  /-- The legitimate initial configurations. -/
  init : σ → Prop
  /-- The one-step transition relation (Postulate 1: state changes only via a step). -/
  step : σ → σ → Prop

namespace System

variable {σ : Type*} (s : System σ)

/--
**Definition (Reachable).**
A state is *reachable* when some initial state can arrive at it by a finite
sequence of steps. Built on Mathlib's reflexive–transitive closure
`Relation.ReflTransGen`, which supplies the induction principle Prop I.1 needs.
-/
def Reachable (x : σ) : Prop :=
  ∃ i, s.init i ∧ Relation.ReflTransGen s.step i x

/--
**Definition (Invariant).**
`P` is an *invariant* of `s` when it holds at every initial state and is
preserved by every step. This is the Floyd–Hoare inductive-invariant condition:
a local, one-step obligation that (by Prop I.1) yields a global guarantee.
-/
def Invariant (P : σ → Prop) : Prop :=
  (∀ x, s.init x → P x) ∧ (∀ x y, s.step x y → P x → P y)

end System

end Euclid.BookI
