/-
  Euclid.BookSM.FirstPassage

  Phase 2, the first-passage layer of the semi-Markov dynamics spec: mean time-to-compromise
  (MTTC) and mean time-to-failure (MTTF) for the four-state process.

  HONESTY / SCOPE. This file gives the **birth-only** (no-recovery) first-passage times:
  failure is the straight descent O→D→C→F, so MTTF is the sum of the compromise sojourns.
  Because the recovery edges (C→D, D→O) can only *delay* failure, this is a sound **lower
  bound** on the true MTTF — never an overstatement. The full recovery-inclusive hitting
  time is the absorbing-chain linear solve `(I − Q)⁻¹·1`; that is DEFERRED to the heavier
  `Mathlib.LinearAlgebra` cycle (see "deferred" in BookSM.lean), not axiomatized here.

  We also take the transient compromise rate `λ` homogeneous across O, D, C. Per-phase rates
  `λ_O, λ_D, λ_C` are a routine generalization (replace the scalar division by a finite sum).
-/
import Euclid.BookSM.Embedded   -- Phase, health, the four-state graph

namespace Euclid.BookSM

open Phase

/-! ## Hops to failure — and why they *are* the health score -/

/-- Number of compromise steps on the straight descent to `Failed` (birth-only path):
    O→D→C→F is 3 hops, D→C→F is 2, C→F is 1, F is already absorbed. -/
def hopsToFailure : Phase → ℕ
  | operational => 3
  | degraded    => 2
  | compromised => 1
  | failed      => 0

/-- The hop count to failure **is** the `Embedded` health score (both run 3,2,1,0). MTTF is
    therefore health amortized by the compromise rate — first passage lands on the ranked
    structure rather than introducing a new one. -/
theorem hopsToFailure_eq_health (p : Phase) : (hopsToFailure p : ℝ) = health p := by
  cases p <;> simp [hopsToFailure, health]

/-! ## Mean time to failure (birth-only) -/

/-- **Mean time to failure** from phase `p` at homogeneous compromise rate `λ`: each of the
    remaining compromise sojourns has exponential mean `1/λ`, so MTTF = hops · (1/λ). -/
noncomputable def mttf (lam : ℝ) (p : Phase) : ℝ := (hopsToFailure p : ℝ) / lam

/-- MTTF is exactly `health / λ` — the headline identity tying first passage to the rank. -/
theorem mttf_eq_health (lam : ℝ) (p : Phase) : mttf lam p = health p / lam := by
  unfold mttf; rw [hopsToFailure_eq_health]

/-- `Failed` is already absorbed: zero further time to failure. -/
theorem mttf_failed (lam : ℝ) : mttf lam failed = 0 := by
  simp [mttf, hopsToFailure]

theorem mttf_nonneg {lam : ℝ} (hlam : 0 < lam) (p : Phase) : 0 ≤ mttf lam p :=
  div_nonneg (by positivity) (le_of_lt hlam)

/-- From any *transient* phase (not yet failed), MTTF is strictly positive. -/
theorem mttf_pos {lam : ℝ} (hlam : 0 < lam) {p : Phase} (hp : p ≠ failed) :
    0 < mttf lam p := by
  unfold mttf
  apply div_pos _ hlam
  cases p <;> first | exact absurd rfl hp | norm_num [hopsToFailure]

/-! ## Monotonicity — the resilience story, told in time -/

/-- **MTTF falls as the compromise rate rises.** A faster compromise rate `λ` shortens every
    sojourn, so failure arrives sooner: MTTF is antitone in `λ`. -/
theorem mttf_antitone_rate {lam₁ lam₂ : ℝ} (h₁ : 0 < lam₁) (h : lam₁ ≤ lam₂) (p : Phase) :
    mttf lam₂ p ≤ mttf lam₁ p := by
  -- `gcongr` discharges both the rate inequality `h` and the nonneg hop-count numerator.
  unfold mttf
  gcongr

/-- **A healthier start fails no sooner.** Health and hop count coincide, so a higher-health
    phase has the larger (or equal) MTTF — the rank orders time-to-failure too. -/
theorem mttf_mono_health {lam : ℝ} (hlam : 0 < lam) {a b : Phase}
    (hab : health a ≤ health b) : mttf lam a ≤ mttf lam b := by
  rw [mttf_eq_health, mttf_eq_health]
  gcongr

/-! ## Mean time to first compromise -/

/-- **Mean time to the first compromise event** (the O→D step) at rate `λ`: the exponential
    sojourn mean of the Operational phase, `1/λ`. -/
noncomputable def mttc (lam : ℝ) : ℝ := 1 / lam

theorem mttc_pos {lam : ℝ} (hlam : 0 < lam) : 0 < mttc lam := by
  unfold mttc; positivity

/-- Failure takes three compromise sojourns: `MTTF(operational) = 3 · MTTC`. The whole
    descent is three copies of the first-passage time to the next phase. -/
theorem mttf_operational_eq_three_mttc (lam : ℝ) :
    mttf lam operational = 3 * mttc lam := by
  simp [mttf, mttc, hopsToFailure]; ring

/-! ## Centrality corollary — time-to-failure shortens with betweenness

If the compromise rate rises with betweenness centrality (Postulate SM.2's direction: a more
central node is compromised faster), then a more central node *fails* sooner. This is the
temporal face of `gtRQ_antitone_bc`: resilience falling with centrality, read as time. -/

/-- **More central ⇒ fails sooner.** Given compromise rates that rise with centrality
    (`rate bc₁ ≤ rate bc₂`, both positive), MTTF is no larger at the higher centrality. -/
theorem mttf_antitone_bc {rate₁ rate₂ : ℝ} (h₁ : 0 < rate₁) (h : rate₁ ≤ rate₂) (p : Phase) :
    mttf rate₂ p ≤ mttf rate₁ p :=
  mttf_antitone_rate h₁ h p

end Euclid.BookSM
