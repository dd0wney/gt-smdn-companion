/-
  GTSMDN.Basic
  Core definitions for the GT-SMDN framework
-/

import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace GTSMDN

/-! ## Core Types -/

/-- A vulnerability with CVSS score in [0, 10] -/
structure Vulnerability where
  cvss : ℝ
  cvss_nonneg : 0 ≤ cvss
  cvss_bounded : cvss ≤ 10

/-- Weight factor for vulnerability assessment in (0, 1] -/
structure Weight where
  val : ℝ
  pos : 0 < val
  bounded : val ≤ 1

/-- System entropy representing security degradation, in [E_min, E_max] -/
structure Entropy where
  val : ℝ
  pos : 0 < val        -- E > 0 (Axiom: Non-Zero Entropy)
  bounded : val < 1    -- E < 1 for practical systems

/-- Recovery rate μ > 0 -/
structure RecoveryRate where
  val : ℝ
  pos : 0 < val

/-- Compromise rate λ > 0 -/
structure CompromiseRate where
  val : ℝ
  pos : 0 < val

/-- Betweenness centrality BC ∈ [0, 1] -/
structure BC where
  val : ℝ
  nonneg : 0 ≤ val
  bounded : val ≤ 1

/-! ## Constants -/

/-- Minimum entropy floor (irreducible uncertainty) -/
def E_MIN : ℝ := 0.01

/-- Maximum practical entropy: E_MAX = 1 - E_MIN
    Symmetric bounds: same irreducible margin at both ends -/
def E_MAX : ℝ := 0.99

theorem E_MIN_pos : 0 < E_MIN := by norm_num [E_MIN]

theorem E_MAX_lt_one : E_MAX < 1 := by norm_num [E_MAX]

theorem E_MIN_lt_E_MAX : E_MIN < E_MAX := by norm_num [E_MIN, E_MAX]

/-! ## Utility Functions -/

/-- Clamp a value to [lo, hi] -/
def clamp (x lo hi : ℝ) : ℝ :=
  max lo (min x hi)

theorem clamp_bounds (x lo hi : ℝ) (h : lo ≤ hi) :
    lo ≤ clamp x lo hi ∧ clamp x lo hi ≤ hi := by
  unfold clamp
  constructor
  · exact le_max_left lo (min x hi)
  · exact max_le (h) (min_le_right x hi)

end GTSMDN
