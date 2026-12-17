/-
  GTSMDN.PriorityFlowChecker
  Executable, certified checker for the Priority Flow rule (Appendix D.2.1)

  `GTSMDN.PriorityFlow` proves the abstract theorem: any architecture obeying
  the strictly-downhill flow rule admits no upstream propagation and is a DAG.
  This module closes the gap to *concrete* architectures: an `ArchSpec` is a
  finite export (named systems with integer priorities, plus directed flows),
  `check` is an executable Boolean audit of the flow rule, and
  `check_downhill`/`toArch` prove that a passing check realizes a
  `PriorityFlowArch` — so `no_upstream`, `flow_acyclic`, and
  `reaches_antisymm` all apply to the exported architecture.

  Certification workflow (scripts/priority_flow/certify.py): translate an
  architecture JSON export into an `ArchSpec` literal, discharge
  `spec.check = true` by `decide`, and the kernel-checked corollary
  `no_upstream_of_check` becomes a machine-verified security certificate for
  that specific architecture. `native_decide` is deliberately avoided: it
  would add the `Lean.ofReduceBool` axiom and fail the project audit gate.
-/

import GTSMDN.PriorityFlow

namespace GTSMDN

/-- Concrete, finite description of an architecture export: named systems
with integer priorities, and directed data-flow edges between named systems.
Integer priorities suffice for exports (criticality tiers); they cast into
the real-valued priority function of `PriorityFlowArch`. -/
structure ArchSpec where
  /-- Declared systems with their criticality scores (first match wins). -/
  priorities : List (String × Int)
  /-- Permitted directed data flows `(from, to)`. -/
  flows : List (String × String)

namespace ArchSpec

/-- Declared priority of a named system, if any. -/
def priorityOf (s : ArchSpec) (n : String) : Option Int :=
  s.priorities.lookup n

/-- Every flow connects *declared* systems and runs strictly downhill. -/
def flowsDownhill (s : ArchSpec) : Bool :=
  s.flows.all fun ab =>
    match s.priorityOf ab.1, s.priorityOf ab.2 with
    | some pa, some pb => decide (pb < pa)
    | _, _ => false

/-- Executable Priority Flow audit: system names are declared at most once,
and every flow connects *declared* systems and runs strictly downhill in
priority. A flow touching an undeclared system fails the check (no silent
default). The uniqueness conjunct matters because `priorityOf` is
`List.lookup` (first match wins): an export declaring `SCADA` twice with
conflicting priorities would otherwise pass on whichever entry came first,
certifying an architecture its author never described. -/
def check (s : ArchSpec) : Bool :=
  decide (s.priorities.map Prod.fst).Nodup && s.flowsDownhill

/-- A passing check rules out duplicate system declarations. -/
theorem check_nodup {s : ArchSpec} (h : s.check = true) :
    (s.priorities.map Prod.fst).Nodup := by
  unfold check at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

/-- `List.lookup` returns the value of any entry whose key is unique. -/
theorem lookup_of_mem_nodup :
    ∀ {l : List (String × Int)} {n : String} {p : Int},
      (l.map Prod.fst).Nodup → (n, p) ∈ l → l.lookup n = some p
  | [], _, _, _, hmem => absurd hmem List.not_mem_nil
  | (k, v) :: tl, n, p, hnd, hmem => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with heq | htl
    · cases heq
      simp [List.lookup]
    · have hne : n ≠ k := by
        rintro rfl
        exact hnd.1 (List.mem_map.mpr ⟨(n, p), htl, rfl⟩)
      have hbeq : (n == k) = false := beq_false_of_ne hne
      simp only [List.lookup, hbeq]
      exact lookup_of_mem_nodup hnd.2 htl

/-- On a passing check, `priorityOf` returns *the* declared priority of any
listed system — not merely the first of several. -/
theorem priorityOf_of_mem {s : ArchSpec} (h : s.check = true)
    {n : String} {p : Int} (hmem : (n, p) ∈ s.priorities) :
    s.priorityOf n = some p :=
  lookup_of_mem_nodup (check_nodup h) hmem

/-- Priorities as reals. Undeclared systems default to 0, but a passing
`check` guarantees every flow endpoint is declared, so the default is never
exercised along a flow edge. -/
noncomputable def realPriority (s : ArchSpec) (n : String) : ℝ :=
  ((s.priorityOf n).getD 0 : ℤ)

/-- Soundness of the audit on single hops: a passing check forces every
flow edge strictly downhill in (real) priority. -/
theorem check_downhill {s : ArchSpec} (h : s.check = true)
    {a b : String} (hab : (a, b) ∈ s.flows) :
    s.realPriority b < s.realPriority a := by
  have hflows : s.flowsDownhill = true := by
    unfold check at h
    simp only [Bool.and_eq_true] at h
    exact h.2
  have hp := List.all_eq_true.mp hflows (a, b) hab
  dsimp only at hp
  rcases hA : s.priorityOf a with _ | pa <;>
    rcases hB : s.priorityOf b with _ | pb <;>
      rw [hA, hB] at hp <;> simp only [decide_eq_true_eq] at hp
  · exact absurd hp (by simp)
  · exact absurd hp (by simp)
  · exact absurd hp (by simp)
  · unfold realPriority
    rw [hA, hB]
    simp only [Option.getD_some]
    exact_mod_cast hp

/-- A checked spec realizes a `PriorityFlowArch`: all theorems of
Appendix D.2.1 (`no_upstream`, `flow_acyclic`, `reaches_antisymm`) now
apply to this concrete architecture. -/
noncomputable def toArch (s : ArchSpec) (h : s.check = true) : PriorityFlowArch where
  Node := String
  priority := s.realPriority
  Flows := fun a b => (a, b) ∈ s.flows
  flow_downhill := fun hab => check_downhill h hab

/-- **Certified no-upstream.** If the audit passes and `low` is declared
with strictly smaller priority than `high`, then no multi-hop permitted
data path leads from `low` to `high`: compromising `low` cannot reach
`high`. This is the per-architecture security certificate. -/
theorem no_upstream_of_check (s : ArchSpec) (h : s.check = true)
    {low high : String} {pl ph : Int}
    (hl : s.priorityOf low = some pl) (hh : s.priorityOf high = some ph)
    (hlt : pl < ph) : ¬ (s.toArch h).Reaches low high := by
  apply (s.toArch h).no_upstream
  show s.realPriority low < s.realPriority high
  unfold realPriority
  rw [hl, hh]
  simp only [Option.getD_some]
  exact_mod_cast hlt

/-- **Certified acyclicity.** A passing audit makes the concrete flow graph
a DAG (reachability is antisymmetric). -/
theorem dag_of_check (s : ArchSpec) (h : s.check = true)
    {a b : String} (hab : (s.toArch h).Reaches a b)
    (hba : (s.toArch h).Reaches b a) : a = b :=
  (s.toArch h).reaches_antisymm hab hba

end ArchSpec

/-! ## Sanity instance

A three-tier Purdue-style export: control (1000) → supervisory (100) →
enterprise (10). The audit passes by kernel evaluation, and the certificate
specialises to: the enterprise historian cannot reach the PLC. -/

/-- Purdue-style example export. -/
def purdueExample : ArchSpec where
  priorities := [("PLC", 1000), ("SCADA", 100), ("Historian", 10)]
  flows := [("PLC", "SCADA"), ("SCADA", "Historian"), ("PLC", "Historian")]

/-- The Purdue example passes the executable audit (kernel-evaluated). -/
theorem purdueExample_checked : purdueExample.check = true := by decide

/-- Certificate: a compromised enterprise historian cannot reach the PLC. -/
example : ¬ (purdueExample.toArch purdueExample_checked).Reaches "Historian" "PLC" :=
  purdueExample.no_upstream_of_check purdueExample_checked rfl rfl (by norm_num)

/-- A malformed export: `SCADA` is declared twice with conflicting priorities.
Its flows are downhill under the *first* declaration, so before the
uniqueness conjunct it would have been certified. -/
def duplicateKeyExample : ArchSpec where
  priorities := [("PLC", 1000), ("SCADA", 100), ("Historian", 10), ("SCADA", 1)]
  flows := [("PLC", "SCADA"), ("SCADA", "Historian")]

/-- Its flows alone would pass — the export is rejected *only* for the duplicate. -/
example : duplicateKeyExample.flowsDownhill = true := by decide

/-- The audit rejects the duplicate declaration (kernel-evaluated). -/
theorem duplicateKeyExample_rejected : duplicateKeyExample.check = false := by decide

end GTSMDN
