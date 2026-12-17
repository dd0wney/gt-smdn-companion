/-
  Euclid.PriorityFlow

  Phase 0 of resting GT-SMDN on the Elements: re-founding the Priority Flow theorem
  (GT-SMDN Appendix D.2.1) on Book I.

  A "priority flow" architecture is a Book I `System` together with a *rank* (priority)
  that every transition strictly lowers. Its security properties — no upstream attack
  path, acyclic propagation — are general facts about *ranked reachability* over
  `System.step`: the published GT-SMDN theorem is an instance of a Book-I fact. GT-SMDN's
  `PriorityFlowArch` maps onto `RankedSystem` with `toSystem.step := Flows`.
-/
import Euclid.BookI
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace Euclid.PriorityFlow

open Euclid.BookI

/--
**Definition (Ranked System).** A Book I `System` with a real-valued rank (priority)
that every step strictly lowers. (GT-SMDN's data-flow rule F: data may flow `a → b` only
when `priority a > priority b`.)
-/
structure RankedSystem (σ : Type*) where
  /-- The underlying Book I system; `step` is the single-hop flow relation. -/
  toSystem : System σ
  /-- The rank / priority (criticality) of each state. -/
  priority : σ → ℝ
  /-- Every permitted step is strictly downhill in rank. -/
  downhill : ∀ a b, toSystem.step a b → priority b < priority a

namespace RankedSystem

variable {σ : Type*} (R : RankedSystem σ)

/-- Multi-hop propagation: the reflexive–transitive closure of the one-step relation —
    the same primitive Book I's `Reachable` is built on, used here as a *binary*
    relation (GT-SMDN's `Reaches`). -/
def Reaches (a b : σ) : Prop := Relation.ReflTransGen R.toSystem.step a b

variable {R}

/-- **Priority is antitone along propagation** (GT-SMDN `priority_antitone`). -/
theorem priority_antitone {a b : σ} (h : R.Reaches a b) :
    R.priority b ≤ R.priority a := by
  induction h with
  | refl => exact le_refl _
  | tail _ hedge ih => exact le_trans (le_of_lt (R.downhill _ _ hedge)) ih

/-- A propagation path either strictly lowers rank or is trivial. -/
theorem priority_strict_or_eq {a b : σ} (h : R.Reaches a b) :
    R.priority b < R.priority a ∨ a = b := by
  induction h with
  | refl => exact Or.inr rfl
  | tail _ hedge ih =>
    rcases ih with hlt | heq
    · exact Or.inl (lt_trans (R.downhill _ _ hedge) hlt)
    · exact Or.inl (heq ▸ R.downhill _ _ hedge)

/-- **No upstream attacks** (GT-SMDN `no_upstream`, "BC(low→high) = 0"). A strictly
    higher-priority state is unreachable from a lower-priority one: compromising `low`
    cannot propagate to `high`. -/
theorem no_upstream {low high : σ} (h : R.priority low < R.priority high) :
    ¬ R.Reaches low high :=
  fun hr => absurd (priority_antitone hr) (not_le.mpr h)

/-- **Flow is acyclic** (GT-SMDN `flow_acyclic`). No single step lies on a cycle. -/
theorem flow_acyclic {a b : σ} (hab : R.toSystem.step a b) : ¬ R.Reaches b a :=
  fun hba => absurd (priority_antitone hba) (not_le.mpr (R.downhill _ _ hab))

/-- **Reachability is a partial order — the flow graph is a DAG** (GT-SMDN
    `reaches_antisymm`). -/
theorem reaches_antisymm {a b : σ} (hab : R.Reaches a b) (hba : R.Reaches b a) : a = b := by
  rcases priority_strict_or_eq hab with hlt | heq
  · exact absurd (priority_antitone hba) (not_le.mpr hlt)
  · exact heq

end RankedSystem

/-! ### Sanity instance — a two-zone OT/IT data diode

OT (priority 1000) may flow to IT (priority 10), never the reverse — so a compromised
IT system cannot reach OT. The book's Appendix-D claim, as an instance of `no_upstream`. -/

/-- `true` = OT (priority 1000), `false` = IT (priority 10); the only flow is OT → IT. -/
def diode : RankedSystem Bool where
  toSystem := { init := fun _ => True, step := fun a b => a = true ∧ b = false }
  priority := fun n => if n then 1000 else 10
  downhill := by rintro a b ⟨ha, hb⟩; subst ha; subst hb; norm_num

/-- A compromised IT system cannot reach OT. -/
example : ¬ diode.Reaches false true :=
  diode.no_upstream (by show (10 : ℝ) < 1000; norm_num)

end Euclid.PriorityFlow
