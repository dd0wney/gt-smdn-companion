/-
  Euclid.BookSM.Embedded

  Phase 2, Sections 1–2 of the semi-Markov dynamics spec: the four-state transition graph
  (Postulate SM.1) and the BC-monotone compromise Postulate (Postulate SM.2).

  HONESTY: `P(cascade) ∝ BC` is empirical (the book flags it so). It enters here ONLY as a
  monotonicity Postulate (`CompromiseBias.mono`) — never a Proposition. The exact functional
  form and constant are left Empirical.
-/
import Euclid.BookSM.SteadyState   -- Phase, gtRQ (via Euclid.Stochastic)
import Euclid.PriorityFlow          -- RankedSystem (Phase 0) — the compromise subgraph is ranked

namespace Euclid.BookSM

open Euclid.BookI Euclid.Stochastic Phase

/-! ## Postulate SM.1 — the four-state transition graph (`Failed` absorbing) -/

/-- The compromise-direction edges (rate family λ): O→D→C→F. -/
def isCompromise : Phase → Phase → Bool
  | operational, degraded   => true
  | degraded,    compromised => true
  | compromised, failed      => true
  | _, _ => false

/-- The recovery-direction edges (rate family μ): C→D, D→O. -/
def isRecovery : Phase → Phase → Bool
  | compromised, degraded    => true
  | degraded,    operational => true
  | _, _ => false

/-- The permitted one-step jumps of Postulate SM.1. -/
def edge (a b : Phase) : Bool := isCompromise a b || isRecovery a b

/-- `Failed` is absorbing: no permitted jump leaves it. -/
theorem failed_absorbing : ∀ b, edge failed b = false := by decide

/-- Book I hook: the four-state process as a `System` (start operational). -/
def phaseSystem : System Phase where
  init := fun s => s = operational
  step := fun a b => edge a b = true

/-! ## Compromise is ranked — a Book-I safety fact (reuses Phase 0) -/

/-- A health score, highest when operational, zero when failed. -/
def health : Phase → ℝ
  | operational => 3
  | degraded    => 2
  | compromised => 1
  | failed      => 0

/-- Every compromise step strictly lowers health. -/
theorem compromise_downhill {a b : Phase} (h : isCompromise a b = true) :
    health b < health a := by
  cases a <;> cases b <;>
    first
      | exact absurd h (by decide)        -- non-compromise edge: `isCompromise = false`
      | (simp only [health]; norm_num)    -- compromise edge: a concrete health drop

/-- The compromise subgraph as a `RankedSystem` (Phase 0): health strictly decreases. -/
def compromiseRanked : Euclid.PriorityFlow.RankedSystem Phase where
  toSystem := { init := fun _ => True, step := fun a b => isCompromise a b = true }
  priority := health
  downhill := fun _ _ h => compromise_downhill h

/-- **No recovery through compromise edges** (an instance of Phase 0's `no_upstream`). A
    healthier phase is unreachable from a sicker one via compromise steps alone — recovery
    genuinely requires the μ edges, which the compromise subgraph omits. -/
theorem no_compromise_recovery {a b : Phase} (h : health a < health b) :
    ¬ compromiseRanked.Reaches a b :=
  Euclid.PriorityFlow.RankedSystem.no_upstream h

/-! ## Postulate SM.2 — BC-monotone compromise (the honest reframing of `P(cascade) ∝ BC`) -/

/-- **Postulate SM.2.** The per-edge compromise probability as a function of betweenness
    centrality `bc ∈ [0,1]`: it stays in `[0,1]` and is **monotone non-decreasing** in `bc`
    — higher centrality, higher compromise probability. The functional form is *Empirical*
    (the book's `P(cascade) ∝ BC`); we postulate only monotonicity. -/
structure CompromiseBias where
  /-- Compromise probability at centrality `bc`. -/
  prob : ℝ → ℝ
  /-- Stays a probability on `[0,1]`. -/
  mem : ∀ bc, bc ∈ Set.Icc (0:ℝ) 1 → prob bc ∈ Set.Icc (0:ℝ) 1
  /-- BC-monotone (the postulate). -/
  mono : MonotoneOn prob (Set.Icc 0 1)

/-- The postulate is satisfiable (non-vacuous): "compromise probability equals centrality"
    is a valid bias. (One admissible form; the real one is Empirical.) -/
def CompromiseBias.identity : CompromiseBias where
  prob := id
  mem := fun _ h => h
  mono := fun _ _ _ _ h => h

/-- **Resilience falls with centrality** (Prop SM.3, the steady-state consequence at the
    GT-RQ level). Higher BC means more compromise pressure (Postulate SM.2's direction), so
    GT-RQ — the resilience quotient — is antitone in `bc`. -/
theorem gtRQ_antitone_bc (mu cr E bc1 bc2 : ℝ)
    (hmu : 0 < mu) (hcr : 0 < cr) (hE : 0 < E) (hbc1 : 0 ≤ bc1) (h : bc1 ≤ bc2) :
    gtRQ mu cr bc2 E ≤ gtRQ mu cr bc1 E := by
  unfold gtRQ resilienceQuotient
  have hc1 : 0 < cr * (1 + bc1) + E := by nlinarith
  have hle : cr * (1 + bc1) + E ≤ cr * (1 + bc2) + E := by nlinarith
  exact div_le_div_of_nonneg_left (le_of_lt hmu) hc1 hle

end Euclid.BookSM
