/-
  GTSMDN.Inhabited
  Witnesses: the assumptions are jointly satisfiable, and the conclusions say
  something where they are.

  Why this file exists
  --------------------
  Every theorem about `GT_RQ_node` is quantified over `RecoveryRate`,
  `CompromiseRate`, `BC` and `Entropy`. If the invariants inside any of those
  structures were jointly unsatisfiable, every one of those theorems would be
  vacuously true and the build would stay green. Nothing in the tree currently
  rules that out.

  The axiom sweep (`scripts/proof_search/audit.py`) checks what a proof rests
  on. It cannot check that the proof is about anything. That is this file.

  Two things are asserted here, and the second is the one with teeth:

  1. Each structure has an inhabitant.
  2. The inhabitant is **interior** -- strictly inside every bound, not sitting
     on one. A witness on its own boundary certifies only that the boundary is
     reachable. `Entropy.lean` records why that distinction is not academic:
     the B.7.6b inequality fails precisely at the entropy floor when
     its floor hypothesis is dropped.

  The scenario is one plant, and the numbers are chosen to be unremarkable: a
  recovery rate twice the compromise rate, a moderately central node, and a
  system a third of the way to maximum entropy.
-/

import GTSMDN.Basic
import GTSMDN.GTRQ
import Mathlib.Data.Real.Basic

namespace GTSMDN.Inhabited

open GTSMDN
open GTSMDN.GTRQ

/-! ## One concrete scenario

Values are exact rationals, not decimals. `0.5` elaborates through
`OfScientific`, and `norm_num` normalises the two sides of an equation into
terms that print identically and are not syntactically equal, so
`gt_rq_evaluates` failed on a residual goal displayed as `1 = 1`. Write
`1 / 2`. -/

/-- CVSS 6.5: a real "high" finding, away from both 0 and 10. -/
noncomputable def vuln : Vulnerability := ⟨13 / 2, by norm_num, by norm_num⟩

/-- Weight 0.6: this vulnerability matters, but is not the only thing that does. -/
noncomputable def weight : Weight := ⟨3 / 5, by norm_num, by norm_num⟩

/-- Entropy 0.3: degraded, and a long way from either bound. -/
noncomputable def entropy : Entropy := ⟨3 / 10, by norm_num, by norm_num⟩

/-- Recovery rate 2.0, against a compromise rate of 0.5: a plant that heals
    faster than it is attacked. -/
noncomputable def recovery : RecoveryRate := ⟨2, by norm_num⟩

noncomputable def compromise : CompromiseRate := ⟨1 / 2, by norm_num⟩

/-- Betweenness 0.4: a node that carries real traffic and is not a cut vertex. -/
noncomputable def bc : BC := ⟨2 / 5, by norm_num, by norm_num⟩

/-! ## Every witness is interior, not on a boundary -/

theorem vuln_is_interior : 0 < vuln.cvss ∧ vuln.cvss < 10 := by
  constructor <;> norm_num [vuln]

theorem weight_is_interior : 0 < weight.val ∧ weight.val < 1 := by
  constructor <;> norm_num [weight]

theorem bc_is_interior : 0 < bc.val ∧ bc.val < 1 := by
  constructor <;> norm_num [bc]

/-- The entropy witness sits inside the *documented* range, not merely inside
    the range the type enforces. See `entropy_admits_a_value_below_the_floor`
    below for why those are different. -/
theorem entropy_is_interior : E_MIN < entropy.val ∧ entropy.val < E_MAX := by
  constructor <;> norm_num [entropy, E_MIN, E_MAX]

/-! ## The conclusions say something here -/

/-- The index evaluates. Not "is positive" -- that is the theorem. This pins the
    number, so any change to the formula reddens rather than silently moves a
    published metric. -/
theorem gt_rq_evaluates : GT_RQ_node recovery compromise bc entropy = 2 := by
  have hden : compromise.val * (1 + bc.val) + entropy.val = 1 := by
    -- `<;> rfl` closes a residual goal if one is left. On Lean 4.30 `norm_num`
    -- closes this goal itself; on the older toolchain it reduces both sides to `(1 : ℝ)` and
    -- stops, because the two sides reach that numeral by different `OfNat`
    -- instance paths and no simp lemma bridges them. The residual goal prints
    -- as `1 = 1` and neither `norm_num` nor `simp` closes it.
    norm_num [compromise, bc, entropy] <;> rfl
  unfold GT_RQ_node
  rw [hden, div_one]
  norm_num [recovery]

/-- `GT_RQ_bounded` gives `0 < GT-RQ < μ/E`. At this witness the interval is
    wide and the value sits well inside it, so the bound is a real constraint
    and not an artefact of a degenerate configuration. -/
theorem gt_rq_bound_is_not_tight :
    0 < GT_RQ_node recovery compromise bc entropy ∧
    GT_RQ_node recovery compromise bc entropy + 4 < recovery.val / entropy.val := by
  rw [gt_rq_evaluates]
  constructor
  · norm_num
  · norm_num [recovery, entropy]

/-! ## A mismatch the exercise turned up -/

/-- `Entropy`'s docstring says "in [E_min, E_max]". Its invariants say
    `0 < val` and `val < 1`. Those are different claims, and this exhibits the
    gap: an `Entropy` can be built below the floor that `E_avg` clamps to.

    Not asserted to be a defect. `E_avg` returns `ℝ` and clamps, so nothing
    currently constructs an `Entropy` from it, and no theorem here needs
    `E_MIN ≤ val`. Recorded so that a future theorem which *does* need the floor
    is written with it as a hypothesis rather than assumed from the comment. -/
theorem entropy_admits_a_value_below_the_floor : ∃ e : Entropy, e.val < E_MIN :=
  ⟨⟨1 / 1000, by norm_num, by norm_num⟩, by norm_num [E_MIN]⟩

end GTSMDN.Inhabited
