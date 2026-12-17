/-
  GTSMDN.SemiMarkov
  GT-RQ as the odds of being secure, and the four-state process behind it

  GT-RQ is the Game-Theoretic Resilience Quotient. This module proves what the
  quotient measures under a stated model:

  MODELLING ASSUMPTION (a postulate, not a theorem). The system alternates between
  Secure and Vulnerable. It leaves Secure at rate `cr·(1+BC) + E` (compromise plus
  decay, with `γ₀ = 1` per month) and returns at rate `μ`. "Vulnerable" means
  compromised, or degraded enough that defences cannot be relied on. It does not
  mean the plant has stopped, and is not the `Vulnerability` (CVE) of `Basic`.

  Under that model GT-RQ = A / (1 − A), where `A` is the long-run share of time Secure.

  NOT PROVED HERE. `A` is defined by the renewal-reward formula. That the formula
  equals the long-run time average is a classical theorem (Howard 1971) that Mathlib
  does not yet support; it is cited, not claimed.
-/

import GTSMDN.GTRQ
import Euclid.BookSM.Sojourn
import Euclid.BookSM.Fundamental

namespace GTSMDN.SemiMarkov

open GTSMDN GTSMDN.GTRQ Euclid.Stochastic Euclid.BookSM

/-! ## GT-RQ is the odds of being secure -/

/-- Rate of leaving Secure: centrality-amplified compromise plus entropy-driven decay. -/
noncomputable def exposureRate (cr : CompromiseRate) (bc : BC) (E : Entropy) : ℝ :=
  cr.val * (1 + bc.val) + E.val

theorem exposureRate_pos (cr : CompromiseRate) (bc : BC) (E : Entropy) : 0 < exposureRate cr bc E :=
  GT_RQ_denom_pos cr bc E

/-- Long-run share of time Secure in the two-state model. -/
noncomputable def secureShare (μ : RecoveryRate) (cr : CompromiseRate) (bc : BC)
    (E : Entropy) : ℝ :=
  availability (exposureRate cr bc E) μ.val

/-- Complement of availability: the share of time in the other state. -/
theorem one_sub_availability {lam mu : ℝ} (h : lam + mu ≠ 0) :
    1 - availability lam mu = lam / (lam + mu) := by
  unfold availability
  rw [eq_div_iff h, sub_mul, div_mul_cancel₀ _ h]
  ring

/-- For any two-state process, the odds of the good state are recovery rate over failure rate. -/
theorem availability_odds {lam mu : ℝ} (h : lam + mu ≠ 0) :
    availability lam mu / (1 - availability lam mu) = mu / lam := by
  rw [one_sub_availability h]
  exact div_div_div_cancel_right₀ h _ _

/-- **GT-RQ is the odds of being secure**: `GT-RQ = A / (1 − A)`. -/
theorem GT_RQ_eq_odds (μ : RecoveryRate) (cr : CompromiseRate) (bc : BC) (E : Entropy) :
    GT_RQ_node μ cr bc E = secureShare μ cr bc E / (1 - secureShare μ cr bc E) :=
  (availability_odds (add_pos (exposureRate_pos cr bc E) μ.pos).ne').symm

/-- **Reading the share back from the score**: `A = GT-RQ / (1 + GT-RQ)`. -/
theorem secureShare_eq (μ : RecoveryRate) (cr : CompromiseRate) (bc : BC) (E : Entropy) :
    secureShare μ cr bc E = GT_RQ_node μ cr bc E / (1 + GT_RQ_node μ cr bc E) := by
  have hd := exposureRate_pos cr bc E
  have hs : exposureRate cr bc E + μ.val ≠ 0 := (add_pos hd μ.pos).ne'
  change μ.val / (exposureRate cr bc E + μ.val) =
    (μ.val / exposureRate cr bc E) / (1 + μ.val / exposureRate cr bc E)
  rw [one_add_div hd.ne', div_div_div_cancel_right₀ hd.ne']

/-- **GT-RQ is not itself the share of time secure.** It always exceeds it. -/
theorem secureShare_lt_GT_RQ (μ : RecoveryRate) (cr : CompromiseRate) (bc : BC) (E : Entropy) :
    secureShare μ cr bc E < GT_RQ_node μ cr bc E :=
  div_lt_div_of_pos_left μ.pos (exposureRate_pos cr bc E) (lt_add_of_pos_right _ μ.pos)

/-- **Attacker advantage is the odds of being vulnerable**: `GT-AA = (1 − A) / A`. -/
theorem GT_AA_eq_odds_vulnerable (μ : RecoveryRate) (cr : CompromiseRate) (bc : BC) (E : Entropy) :
    GT_AA μ cr bc E = (1 - secureShare μ cr bc E) / secureShare μ cr bc E := by
  rw [GT_AA_eq_inv, GT_RQ_eq_odds, inv_div]

/-- **Band edges transfer exactly.** A score is below `r` precisely when the share
    of time secure is below `r / (1 + r)`, so each band is an interval of shares. -/
theorem GT_RQ_lt_iff_secureShare_lt (μ : RecoveryRate) (cr : CompromiseRate) (bc : BC)
    (E : Entropy) {r : ℝ} (hr : 0 < r) :
    GT_RQ_node μ cr bc E < r ↔ secureShare μ cr bc E < r / (1 + r) := by
  have hR := GT_RQ_pos μ cr bc E
  rw [secureShare_eq, div_lt_div_iff₀ (by linarith) (by linarith)]
  constructor <;> intro h <;> nlinarith

/-- The five band edges 0.10, 0.25, 0.50, 1.00, 2.00 as shares of time secure. -/
theorem band_edges :
    (0.10 : ℝ) / (1 + 0.10) = 1 / 11 ∧ (0.25 : ℝ) / (1 + 0.25) = 1 / 5 ∧
      (0.50 : ℝ) / (1 + 0.50) = 1 / 3 ∧ (1.00 : ℝ) / (1 + 1.00) = 1 / 2 ∧
      (2.00 : ℝ) / (1 + 2.00) = 2 / 3 := by
  norm_num

/-! ## Why "semi-Markov": only the mean dwell times matter in the long run -/

/-- **Only the means enter.** `Sojourn` records a dwell-time law by its mean alone, so
    the renewal-reward odds of being Secure are mean secure time over mean vulnerable time. -/
theorem odds_eq_mean_ratio (sec vul : Sojourn) :
    smSteady (fun _ : Fin 2 => 1) ![sec.mean, vul.mean] 0 /
        (1 - smSteady (fun _ : Fin 2 => 1) ![sec.mean, vul.mean] 0) = sec.mean / vul.mean := by
  have hs : sec.mean + vul.mean ≠ 0 := (add_pos sec.mean_pos vul.mean_pos).ne'
  have hA : smSteady (fun _ : Fin 2 => 1) ![sec.mean, vul.mean] 0 =
      availability vul.mean sec.mean := by
    simp [smSteady, steadyState, availability, Fin.sum_univ_two, add_comm]
  rw [hA]
  exact availability_odds (by rwa [add_comm])

/-- So GT-RQ needs only that the mean secure time is `1 / exposureRate` and
    the mean vulnerable time is `1 / μ`. Nothing has to be exponential. -/
theorem GT_RQ_eq_mean_ratio (μ : RecoveryRate) (cr : CompromiseRate) (bc : BC) (E : Entropy)
    (sec vul : Sojourn) (hsec : sec.mean = 1 / exposureRate cr bc E)
    (hvul : vul.mean = 1 / μ.val) :
    GT_RQ_node μ cr bc E = sec.mean / vul.mean := by
  rw [hsec, hvul, div_div_div_eq, one_mul, mul_one]
  rfl

/-! ## The four-state process: Operational, Degraded, Compromised, Failed -/

/-- **Four-state odds of being Operational**, with failures repaired: `a·m_O` over
    `m_D + b·m_C`, where `a`, `b` are the recover and compromise branches out of
    Degraded and `m` the mean dwell times. The algebra holds for any positive `a`, `b`;
    `availabilityFour` is the stationary share only when `a + b = 1` (`nu_stationary`). -/
theorem fourState_odds {a b : ℝ} {m : Fin 3 → ℝ} (ha : 0 < a) (hb : 0 < b)
    (h0 : 0 < m 0) (h1 : 0 < m 1) (h2 : 0 < m 2) :
    availabilityFour a b m / (1 - availabilityFour a b m) = a * m 0 / (m 1 + b * m 2) := by
  rw [availabilityFour_eq]
  exact availability_odds (by positivity)

/-- **The mean times to failure are the only solution of the first-passage
    equations.** `Euclid.BookSM.Fundamental` exhibits a solution; this shows there
    is no other, so `mttfO`, `mttfD`, `mttfC` are determined by the model. -/
theorem mttf_unique {a b d e mO mD mC tO tD tC : ℝ} (hab : a + b = 1) (hde : d + e = 1)
    (hb : b ≠ 0) (he : e ≠ 0)
    (hO : tO = mO + tD) (hD : tD = mD + a * tO + b * tC) (hC : tC = mC + d * tD) :
    tO = mttfO a b e mO mD mC ∧ tD = mttfD a b e mO mD mC ∧ tC = mttfC a b d e mO mD mC := by
  have key : tD = mttfD a b e mO mD mC := by
    unfold mttfD
    rw [eq_div_iff (mul_ne_zero hb he)]
    subst hO hC
    linear_combination hD + tD * hab + b * tD * hde
  exact ⟨by rw [hO, key]; rfl, key, by rw [hC, key]; rfl⟩

end GTSMDN.SemiMarkov
