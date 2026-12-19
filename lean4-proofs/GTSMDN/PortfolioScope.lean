/-
  GTSMDN.PortfolioScope
  Where the Process Score moves the wrong way

  Definition B.7.5g bins each scored system by its worst unpatched CVSS score
  into Low, Medium, High and Critical, and takes the Shannon entropy `H` of the
  shares. Definition B.7.5h turns it into the Process Score
  `100 · (1 − H / 2)`, with `H` in bits. A system with no known unpatched CVE
  is not scored and is left out of the bins.

  This module records the counterexample that bounds the informal reading of
  that score: patching a system can raise `H` and lower the Process Score.
  Entropy over bins measures how evenly the scored systems are spread, and
  taking a system out of the largest bin makes the spread more even.

  `H` here is in nats (`Real.negMulLog` uses the natural logarithm) and the
  divisor is `log 4`, which is `2` bits in nats. `H_nats / log 4 = H_bits / 2`,
  so the score is the book's, and every inequality on `H` is the same in bits.
-/

import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

open Real

namespace GTSMDN.PortfolioScope

/-- Systems per severity bin, among the scored systems only. Index `0` is Low,
`1` Medium, `2` High, `3` Critical. -/
abbrev BinCounts := Fin 4 → ℕ

/-- The bin `n` of Definition B.7.5g: the number of scored systems. -/
def scored (c : BinCounts) : ℕ := ∑ k, c k

/-- Shannon entropy of the bin shares, in nats. An empty bin adds `0`, which is
the book's convention `0 · log 0 = 0`. With no scored system every share is
`0 / 0 = 0`, so `H = 0`. -/
noncomputable def binH (c : BinCounts) : ℝ :=
  ∑ k, negMulLog ((c k : ℝ) / scored c)

/-- The Process Score of Definition B.7.5h, `100 · (1 − H / H_max)` with
`H_max = log 4` nats, which is `2` bits. -/
noncomputable def processScore (c : BinCounts) : ℝ :=
  100 * (1 - binH c / log 4)

/-- Three Critical systems and one Low. -/
def threeCriticalOneLow : BinCounts := ![1, 0, 0, 3]

/-- The same fleet after one Critical system is patched to "none known" and so
leaves the bins: two Critical and one Low. -/
def twoCriticalOneLow : BinCounts := ![1, 0, 0, 2]

/-- With only Low and Critical bins in use, `H` is the binary entropy of the
Critical share. -/
private theorem binH_low_critical (a b : ℕ) (hab : 0 < a + b) :
    binH ![a, 0, 0, b] = binEntropy ((b : ℝ) / (a + b)) := by
  have hpos : (0 : ℝ) < (a : ℝ) + b := by exact_mod_cast hab
  have hs : (scored ![a, 0, 0, b] : ℝ) = (a : ℝ) + b := by
    simp [scored, Fin.sum_univ_four]
  have hone : 1 - (b : ℝ) / (a + b) = (a : ℝ) / (a + b) := by
    field_simp
    ring
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, hone, binH, hs]
  simp [Fin.sum_univ_four]
  ring

/-- **A patch can lower the Process Score.** Three Critical systems and one Low
give `H = binEntropy (3/4)`, about 0.81 bits. Patch one Critical system to
"none known": two Critical and one Low give `H = binEntropy (2/3)`, about 0.92
bits. `H` rises and the Process Score falls, although the fleet is safer. The
cause is the metric, not the number of bins: binary entropy falls on
`[1/2, 1]`, and the patch moves the Critical share from `3/4` towards `1/2`.
The inequality is stated in nats; dividing by `log 2` gives the same one in
bits. -/
theorem patch_can_lower_process_score :
    binH threeCriticalOneLow < binH twoCriticalOneLow ∧
      processScore twoCriticalOneLow < processScore threeCriticalOneLow := by
  have hH : binH threeCriticalOneLow < binH twoCriticalOneLow := by
    rw [threeCriticalOneLow, twoCriticalOneLow,
      binH_low_critical 1 3 (by norm_num), binH_low_critical 1 2 (by norm_num)]
    apply binEntropy_strictAntiOn
    · constructor <;> norm_num
    · constructor <;> norm_num
    · norm_num
  refine ⟨hH, ?_⟩
  have hlog : 0 < log (4 : ℝ) := log_pos (by norm_num)
  unfold processScore
  have := div_lt_div_of_pos_right hH hlog
  linarith

/-- **No scored system: the ceiling.** When no system has a known unpatched
CVE, every share is `0`, `H = 0`, and the Process Score is `100`. That is a
ceiling on what the score can say, not evidence that the site is secure. -/
theorem processScore_of_none_scored (c : BinCounts) (h : scored c = 0) :
    processScore c = 100 := by
  simp [processScore, binH, h]

end GTSMDN.PortfolioScope
