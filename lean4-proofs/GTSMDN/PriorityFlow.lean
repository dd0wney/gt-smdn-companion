/-
  GTSMDN.PriorityFlow
  Formalization of the Priority Flow Theorem (Appendix D.2.1)

  Model: an architecture is a node type with a real-valued priority
  (criticality) function and a data-flow relation `Flows` obeying the flow
  rule F of Appendix D: data may flow a → b only if P(a) > P(b) (strictly
  downhill). Multi-hop propagation `Reaches` is the reflexive–transitive
  closure of `Flows`.

  Verified claims of Theorem D.2.1:
  * `priority_antitone` — priority never increases along any propagation path.
  * `no_upstream`       — no propagation path from a lower-priority system to
                          a strictly higher-priority one (upstream attacks
                          impossible; "BC(S_low → S_high) = 0" in the book's
                          phrasing, since the set of such paths is empty).
  * `flow_acyclic`      — no flow edge lies on a cycle.
  * `reaches_antisymm`  — reachability is a partial order, i.e. the flow
                          graph is a DAG.
-/

import Mathlib.Data.Real.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.NormNum

namespace GTSMDN

/-- A system architecture satisfying the Priority Flow rule (Appendix D,
flow rule F): a single-hop data flow `a → b` exists only when the priority
of `a` strictly exceeds the priority of `b`. -/
structure PriorityFlowArch where
  /-- System nodes (servers, PLCs, zones, humans-as-systems). -/
  Node : Type
  /-- Criticality score P : Systems → ℝ (Appendix D priority function). -/
  priority : Node → ℝ
  /-- Single-hop data-flow relation (a data diode edge `a → b`). -/
  Flows : Node → Node → Prop
  /-- The Priority Flow rule: every permitted flow is strictly downhill. -/
  flow_downhill : ∀ {a b : Node}, Flows a b → priority b < priority a

namespace PriorityFlowArch

variable (A : PriorityFlowArch)

/-- Multi-hop data propagation: reflexive–transitive closure of single-hop
flow. `Reaches a b` means data (and therefore compromise) originating at `a`
can propagate to `b`. -/
def Reaches : A.Node → A.Node → Prop :=
  Relation.ReflTransGen A.Flows

/-- Propagation is reflexive: a system always "reaches" itself. -/
theorem reaches_refl (a : A.Node) : A.Reaches a a :=
  Relation.ReflTransGen.refl

/-- Propagation is transitive. -/
theorem reaches_trans {a b c : A.Node} (hab : A.Reaches a b) (hbc : A.Reaches b c) :
    A.Reaches a c :=
  Relation.ReflTransGen.trans hab hbc

/-- Priority never increases along a propagation path. -/
theorem priority_antitone {a b : A.Node} (h : A.Reaches a b) :
    A.priority b ≤ A.priority a := by
  induction h with
  | refl => exact le_refl _
  | tail _ hedge ih => exact le_trans (le_of_lt (A.flow_downhill hedge)) ih

/-- A propagation path that traverses at least one flow edge strictly lowers
priority: `Reaches a b` forces `P(b) < P(a)` unless `a = b`. -/
theorem priority_strict_or_eq {a b : A.Node} (h : A.Reaches a b) :
    A.priority b < A.priority a ∨ a = b := by
  induction h with
  | refl => exact Or.inr rfl
  | tail _ hedge ih =>
    rcases ih with hlt | heq
    · exact Or.inl (lt_trans (A.flow_downhill hedge) hlt)
    · exact Or.inl (heq ▸ A.flow_downhill hedge)

/-- **Theorem D.2.1, security property (no upstream attacks).** If system
`high` has strictly greater priority than system `low`, then no propagation
path exists from `low` to `high`: an attacker who compromises `low` cannot
reach `high` through permitted data flows. The set of upstream attack paths
is empty — the book's "BC(S_low → S_high) = 0". -/
theorem no_upstream {low high : A.Node}
    (h : A.priority low < A.priority high) : ¬ A.Reaches low high :=
  fun hr => absurd (A.priority_antitone hr) (not_le.mpr h)

/-- **Theorem D.2.1, DAG property (edge form).** No flow edge lies on a
cycle: if data flows `a → b` in one hop, no propagation path returns from
`b` to `a`. -/
theorem flow_acyclic {a b : A.Node} (hab : A.Flows a b) : ¬ A.Reaches b a :=
  fun hba => absurd (A.priority_antitone hba) (not_le.mpr (A.flow_downhill hab))

/-- **Theorem D.2.1, DAG property (global form).** Reachability is
antisymmetric, hence a partial order: the flow graph contains no nontrivial
cycles at all. -/
theorem reaches_antisymm {a b : A.Node}
    (hab : A.Reaches a b) (hba : A.Reaches b a) : a = b := by
  rcases A.priority_strict_or_eq hab with hlt | heq
  · exact absurd (A.priority_antitone hba) (not_le.mpr hlt)
  · exact heq

end PriorityFlowArch

/-! ## Sanity instance

A minimal two-node OT/IT architecture with a single diode edge OT → IT,
using the book's priority weights (OT availability 1000, IT availability 10).
The security property specialises exactly as Appendix D claims: IT cannot
reach OT. -/

/-- Two-node example: `true` = OT (priority 1000), `false` = IT (priority 10),
single permitted flow OT → IT. -/
def diodeExample : PriorityFlowArch where
  Node := Bool
  priority := fun n => if n then 1000 else 10
  Flows := fun a b => a = true ∧ b = false
  flow_downhill := by
    rintro a b ⟨ha, hb⟩
    subst ha; subst hb
    norm_num

/-- In the diode example, a compromised IT system cannot reach OT. -/
example : ¬ diodeExample.Reaches false true := by
  apply diodeExample.no_upstream
  show (10 : ℝ) < 1000
  norm_num

end GTSMDN
