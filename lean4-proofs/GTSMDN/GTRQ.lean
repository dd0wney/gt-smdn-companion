/-
  GTSMDN.GTRQ
  Game-Theoretic Resilience Quotient definitions and theorems
-/

import GTSMDN.Basic
import GTSMDN.Entropy
import GTSMDN.Graph.CutEdge
import Mathlib.Data.Real.Basic
import Euclid.Stochastic   -- the Euclidian stochastic lens (resilience quotient)

namespace GTSMDN.GTRQ

open GTSMDN

/-! ## Definition B.6.1: GT-RQ Metric -/

/-- Node-focused GT-RQ (simplified form from Chapter 2)
    GT-RQ = μ / (cr × (1 + BC_max) + E)
-/
noncomputable def GT_RQ_node (μ : RecoveryRate) (cr : CompromiseRate) (bc_max : BC) (E : Entropy) : ℝ :=
  μ.val / (cr.val * (1 + bc_max.val) + E.val)

/-- **Grounding (B.6.1 on the Elements).** The node GT-RQ is *definitionally* the
    Euclidian stochastic lens's resilience quotient `Euclid.Stochastic.gtRQ` — recovery
    over centrality-amplified compromise pressure `cr·(1+BC)`, plus the entropy floor `E`.
    So the B.6.2 bounds below are corollaries of the Elements (`gtRQ_pos`/`gtRQ_finite`),
    not independently re-proved. -/
theorem GT_RQ_node_eq (μ : RecoveryRate) (cr : CompromiseRate) (bc_max : BC) (E : Entropy) :
    GT_RQ_node μ cr bc_max E = Euclid.Stochastic.gtRQ μ.val cr.val bc_max.val E.val :=
  rfl

/-- Edge-aware GT-RQ (complete form from Appendix B)
    GT-RQ = μ / (cr × (1 + BC_node_max + BC_edge_max) + E)
-/
noncomputable def GT_RQ_edge (μ : RecoveryRate) (cr : CompromiseRate)
    (bc_node_max bc_edge_max : BC) (E : Entropy) : ℝ :=
  μ.val / (cr.val * (1 + bc_node_max.val + bc_edge_max.val) + E.val)

/-! ## Theorem B.6.2: GT-RQ Bounds -/

/-- The denominator of GT-RQ is always positive -/
theorem GT_RQ_denom_pos (cr : CompromiseRate) (bc_max : BC) (E : Entropy) :
    0 < cr.val * (1 + bc_max.val) + E.val := by
  have h1 : 0 < cr.val := cr.pos
  have h2 : 0 ≤ bc_max.val := bc_max.nonneg
  have h3 : 0 < E.val := E.pos
  have h4 : 0 < 1 + bc_max.val := by linarith
  have h5 : 0 < cr.val * (1 + bc_max.val) := mul_pos h1 h4
  linarith

/-- GT-RQ is strictly positive: 0 < GT-RQ.
    Grounded: a one-line corollary of the Elements' `Euclid.Stochastic.gtRQ_pos`. -/
theorem GT_RQ_pos (μ : RecoveryRate) (cr : CompromiseRate) (bc_max : BC) (E : Entropy) :
    0 < GT_RQ_node μ cr bc_max E := by
  rw [GT_RQ_node_eq]
  exact Euclid.Stochastic.gtRQ_pos μ.val cr.val bc_max.val E.val μ.pos cr.pos bc_max.nonneg E.pos

/-- GT-RQ is finite (bounded above for any configuration).
    Grounded: a one-line corollary of the Elements' `Euclid.Stochastic.gtRQ_finite`. -/
theorem GT_RQ_finite (μ : RecoveryRate) (cr : CompromiseRate) (bc_max : BC) (E : Entropy) :
    GT_RQ_node μ cr bc_max E < μ.val / E.val := by
  rw [GT_RQ_node_eq]
  exact Euclid.Stochastic.gtRQ_finite μ.val cr.val bc_max.val E.val μ.pos cr.pos bc_max.nonneg E.pos

/-- Main theorem: 0 < GT-RQ < ∞ for all valid configurations
    (Theorem B.6.2 from Appendix B)
-/
theorem GT_RQ_bounded (μ : RecoveryRate) (cr : CompromiseRate) (bc_max : BC) (E : Entropy) :
    0 < GT_RQ_node μ cr bc_max E ∧ GT_RQ_node μ cr bc_max E < μ.val / E.val :=
  ⟨GT_RQ_pos μ cr bc_max E, GT_RQ_finite μ cr bc_max E⟩

/-! ## Corollary B.6.3: Entropy Floor -/

/-- Even under optimal defense, GT-RQ is bounded: nonzero and finite.
    The entropy floor E > 0 prevents the denominator from vanishing,
    and the compromise rate term ensures GT-RQ < μ/E. -/
theorem entropy_prevents_singularity (μ : RecoveryRate) (cr : CompromiseRate)
    (bc : BC) (E : Entropy) :
    GT_RQ_node μ cr bc E ≠ 0 ∧ GT_RQ_node μ cr bc E < μ.val / E.val := by
  exact ⟨ne_of_gt (GT_RQ_pos μ cr bc E), GT_RQ_finite μ cr bc E⟩

/-! ## Theorem B.7.1a: Edge Inclusion Necessity -/

/-- Node-only GT-RQ overestimates resilience when edges have high BC
    GT-RQ_node ≥ GT-RQ_edge
-/
theorem node_overestimates_edge (μ : RecoveryRate) (cr : CompromiseRate)
    (bc_node bc_edge : BC) (E : Entropy) :
    GT_RQ_node μ cr bc_node E ≥ GT_RQ_edge μ cr bc_node bc_edge E := by
  unfold GT_RQ_node GT_RQ_edge
  -- GT_RQ_node has smaller denominator, so larger value
  -- We need: μ/denom_edge ≤ μ/denom_node
  -- Using: div_le_div_of_nonneg_left (ha : 0 ≤ a) (hc : 0 < c) (h : c ≤ b) : a / b ≤ a / c
  have h_denom_node_pos : 0 < cr.val * (1 + bc_node.val) + E.val := GT_RQ_denom_pos cr bc_node E
  have h_denom_le : cr.val * (1 + bc_node.val) + E.val ≤ cr.val * (1 + bc_node.val + bc_edge.val) + E.val := by
    have h : cr.val * bc_edge.val ≥ 0 := mul_nonneg (le_of_lt cr.pos) bc_edge.nonneg
    linarith
  exact div_le_div_of_nonneg_left (le_of_lt μ.pos) h_denom_node_pos h_denom_le

/-- **Theorem B.7.1a, strict form.** The overestimate is strict exactly when some
    edge carries positive centrality. -/
theorem node_gt_edge_iff (μ : RecoveryRate) (cr : CompromiseRate)
    (bc_node bc_edge : BC) (E : Entropy) :
    GT_RQ_edge μ cr bc_node bc_edge E < GT_RQ_node μ cr bc_node E ↔ 0 < bc_edge.val := by
  have hn := GT_RQ_denom_pos cr bc_node E
  have he : 0 < cr.val * (1 + bc_node.val + bc_edge.val) + E.val := by
    nlinarith [mul_nonneg cr.pos.le bc_edge.nonneg]
  unfold GT_RQ_node GT_RQ_edge
  rw [div_lt_div_iff_of_pos_left μ.pos he hn]
  constructor
  · intro h
    exact pos_of_mul_pos_right (by linarith : 0 < cr.val * bc_edge.val) cr.pos.le
  · intro h
    nlinarith [mul_pos cr.pos h]

/-! ## Monotonicity in entropy -/

/-- More entropy means strictly less resilience. -/
theorem GT_RQ_node_strictAnti_entropy (μ : RecoveryRate) (cr : CompromiseRate) (bc : BC)
    {E₁ E₂ : Entropy} (h : E₁.val < E₂.val) :
    GT_RQ_node μ cr bc E₂ < GT_RQ_node μ cr bc E₁ :=
  div_lt_div_of_pos_left μ.pos (GT_RQ_denom_pos cr bc E₁) (by linarith)

theorem GT_RQ_node_antitone_entropy (μ : RecoveryRate) (cr : CompromiseRate) (bc : BC)
    {E₁ E₂ : Entropy} (h : E₁.val ≤ E₂.val) :
    GT_RQ_node μ cr bc E₂ ≤ GT_RQ_node μ cr bc E₁ :=
  div_le_div_of_nonneg_left μ.pos.le (GT_RQ_denom_pos cr bc E₁) (by linarith)

/-- **`E_max` is the conservative choice.** For the same tracked CVEs, scoring
    entropy by the worst vulnerability never reports more resilience than scoring
    it by the weighted average. Both are taken before any patch (`P = ∅`). -/
theorem GT_RQ_maxEntropy_le_avgEntropy {ι : Type*} [DecidableEq ι] (T : Finset ι)
    (v : ι → Vulnerability) (w : ι → Weight)
    (μ : RecoveryRate) (cr : CompromiseRate) (bc : BC) :
    GT_RQ_node μ cr bc (Entropy.maxEntropy T ∅ v) ≤
      GT_RQ_node μ cr bc (Entropy.avgEntropy T v w) :=
  GT_RQ_node_antitone_entropy μ cr bc (Entropy.avgEntropy_le_maxEntropy T v w)

/-! ## The master equation: `γ₀` and the choice of time unit

`μ` and `λ` are rates; `E` is dimensionless. The master equation
`μ / (λ(1+BC) + γ₀E)` converts `E` with a reference rate `γ₀`. The definitions
above are the case `γ₀ = 1`, i.e. rates quoted per assessment window `τ₀`. -/

/-- GT-RQ with an explicit reference decay rate `γ₀`. -/
noncomputable def GT_RQ_master (μ cr bc γ₀ E : ℝ) : ℝ :=
  μ / (cr * (1 + bc) + γ₀ * E)

theorem GT_RQ_master_one (μ : RecoveryRate) (cr : CompromiseRate) (bc : BC) (E : Entropy) :
    GT_RQ_master μ.val cr.val bc.val 1 E.val = GT_RQ_node μ cr bc E := by
  simp [GT_RQ_master, GT_RQ_node]

/-- **Unit invariance.** Changing the time unit rescales every rate by the same
    `c`; GT-RQ is unchanged provided `γ₀` is rescaled too. -/
theorem GT_RQ_master_unit_invariant (μ cr bc γ₀ E : ℝ) {c : ℝ} (hc : c ≠ 0) :
    GT_RQ_master (c * μ) (c * cr) bc (c * γ₀) E = GT_RQ_master μ cr bc γ₀ E := by
  unfold GT_RQ_master
  rw [show c * cr * (1 + bc) + c * γ₀ * E = c * (cr * (1 + bc) + γ₀ * E) by ring,
    mul_div_mul_left _ _ hc]

/-- **Why `τ₀` must be fixed.** Converting `μ` and `λ` to a longer unit (`c > 1`,
    e.g. `c = 12` from monthly to yearly) while leaving `γ₀` at its old value
    strictly inflates GT-RQ for every valid system. -/
theorem GT_RQ_master_inflates_of_fixed_gamma (μ : RecoveryRate) (cr : CompromiseRate)
    (bc : BC) (E : Entropy) {γ₀ c : ℝ} (hγ : 0 < γ₀) (hc : 1 < c) :
    GT_RQ_master μ.val cr.val bc.val γ₀ E.val <
      GT_RQ_master (c * μ.val) (c * cr.val) bc.val γ₀ E.val := by
  have hc0 : 0 < c := one_pos.trans hc
  have hA : 0 < cr.val * (1 + bc.val) := mul_pos cr.pos (by linarith [bc.nonneg])
  have hG : 0 < γ₀ * E.val := mul_pos hγ E.pos
  unfold GT_RQ_master
  rw [div_lt_div_iff₀ (by positivity) (by nlinarith [mul_pos hc0 hA])]
  nlinarith [mul_pos μ.pos (mul_pos (sub_pos.mpr hc) hG)]

/-! ## Attacker advantage: `GT-AA = 1 / GT-RQ` (Chapter 13) -/

/-- Attacker advantage, the exact reciprocal of GT-RQ. -/
noncomputable def GT_AA (μ : RecoveryRate) (cr : CompromiseRate) (bc : BC) (E : Entropy) : ℝ :=
  (cr.val * (1 + bc.val) + E.val) / μ.val

theorem GT_AA_eq_inv (μ : RecoveryRate) (cr : CompromiseRate) (bc : BC) (E : Entropy) :
    GT_AA μ cr bc E = (GT_RQ_node μ cr bc E)⁻¹ :=
  (inv_div _ _).symm

/-- Dropping the entropy term gives a strict **lower bound** on attacker
    advantage, never an estimate from above. -/
theorem entropy_free_lt_GT_AA (μ : RecoveryRate) (cr : CompromiseRate) (bc : BC)
    (E : Entropy) : cr.val * (1 + bc.val) / μ.val < GT_AA μ cr bc E :=
  div_lt_div_of_pos_right (by linarith [E.pos]) μ.pos

/-- The `GT-RQ = 1` line of the interpretation scale: the defender is ahead
    exactly when recovery exceeds compromise pressure plus decay. -/
theorem one_lt_GT_RQ_iff (μ : RecoveryRate) (cr : CompromiseRate) (bc : BC) (E : Entropy) :
    1 < GT_RQ_node μ cr bc E ↔ cr.val * (1 + bc.val) + E.val < μ.val :=
  one_lt_div (GT_RQ_denom_pos cr bc E)

/-! ## Protection-weighted GT-RQ (Appendix B, bridged from `Graph.CutEdge`)

The protection-weighted form replaces raw centralities with the combined
criticality `Φ = Φ^node + Φ^edge` (`FinDigraph.phiTotal`): structural
betweenness multiplied by ease-of-compromise weights. It is stated over any
real `Φ ≥ 0` so the bounds hold independently of how `Φ` was computed; the
bridge `GT_RQ_weighted_phiTotal_pos` instantiates it at a concrete graph. -/

/-- Protection-weighted GT-RQ: `μ / (cr × (1 + Φ) + E)` with `Φ = Φ^node + Φ^edge`. -/
noncomputable def GT_RQ_weighted (μ : RecoveryRate) (cr : CompromiseRate) (phi : ℝ)
    (E : Entropy) : ℝ :=
  μ.val / (cr.val * (1 + phi) + E.val)

/-- When `Φ = BC_node + BC_edge`, the weighted form is exactly the edge-aware
    form. `GT_RQ_weighted_singleton` instantiates this on a concrete graph. Note `Φ^node = Σ BC(v)·w(v)` is unbounded in `n`, unlike the max
    forms (each ≤ 1), so posture bands calibrated on the max forms do not
    transfer to unnormalised `Φ`. -/
theorem GT_RQ_weighted_eq_edge (μ : RecoveryRate) (cr : CompromiseRate)
    (bc_node bc_edge : BC) (E : Entropy) :
    GT_RQ_weighted μ cr (bc_node.val + bc_edge.val) E = GT_RQ_edge μ cr bc_node bc_edge E := by
  unfold GT_RQ_weighted GT_RQ_edge
  rw [add_assoc]

theorem GT_RQ_weighted_denom_pos (cr : CompromiseRate) {phi : ℝ} (hphi : 0 ≤ phi)
    (E : Entropy) : 0 < cr.val * (1 + phi) + E.val := by
  have := mul_pos cr.pos (by linarith : (0 : ℝ) < 1 + phi)
  linarith [E.pos]

/-- `0 < GT-RQ_weighted` whenever `Φ ≥ 0`. -/
theorem GT_RQ_weighted_pos (μ : RecoveryRate) (cr : CompromiseRate) {phi : ℝ}
    (hphi : 0 ≤ phi) (E : Entropy) : 0 < GT_RQ_weighted μ cr phi E :=
  div_pos μ.pos (GT_RQ_weighted_denom_pos cr hphi E)

/-- `GT-RQ_weighted < μ / E`: the compromise term is strictly positive, so the
    entropy-only ceiling is never reached. -/
theorem GT_RQ_weighted_finite (μ : RecoveryRate) (cr : CompromiseRate) {phi : ℝ}
    (hphi : 0 ≤ phi) (E : Entropy) : GT_RQ_weighted μ cr phi E < μ.val / E.val := by
  unfold GT_RQ_weighted
  apply div_lt_div_of_pos_left μ.pos E.pos
  have := mul_pos cr.pos (by linarith : (0 : ℝ) < 1 + phi)
  linarith

/-- Hardening is never harmful: lowering the weighted criticality `Φ₂ ≤ Φ₁`
    (adding EDR, segmenting an edge, training a person) cannot lower GT-RQ. -/
theorem GT_RQ_weighted_antitone_phi (μ : RecoveryRate) (cr : CompromiseRate)
    {phi₁ phi₂ : ℝ} (h₂ : 0 ≤ phi₂) (h : phi₂ ≤ phi₁) (E : Entropy) :
    GT_RQ_weighted μ cr phi₁ E ≤ GT_RQ_weighted μ cr phi₂ E := by
  unfold GT_RQ_weighted
  apply div_le_div_of_nonneg_left (le_of_lt μ.pos) (GT_RQ_weighted_denom_pos cr h₂ E)
  have := mul_le_mul_of_nonneg_left h (le_of_lt cr.pos)
  nlinarith

/-- Strict form: any genuine reduction in `Φ` strictly raises GT-RQ, because the
    compromise rate is strictly positive. -/
theorem GT_RQ_weighted_strictAnti_phi (μ : RecoveryRate) (cr : CompromiseRate)
    {phi₁ phi₂ : ℝ} (h₂ : 0 ≤ phi₂) (h : phi₂ < phi₁) (E : Entropy) :
    GT_RQ_weighted μ cr phi₁ E < GT_RQ_weighted μ cr phi₂ E := by
  unfold GT_RQ_weighted
  apply div_lt_div_of_pos_left μ.pos (GT_RQ_weighted_denom_pos cr h₂ E)
  have := mul_lt_mul_of_pos_left h cr.pos
  nlinarith

/-- **Bridge from `Graph.CutEdge`.** For any concrete graph and nonnegative
    protection weights, GT-RQ evaluated at the graph's `phiTotal` is positive and
    finite. -/
theorem GT_RQ_weighted_phiTotal_bounded {n : ℕ} (g : FinDigraph n)
    (V : Finset (Fin n)) (Es : Finset (Fin n × Fin n))
    (wN : Fin n → ℚ) (wE : (Fin n × Fin n) → ℚ)
    (hN : ∀ v, 0 ≤ wN v) (hE : ∀ e, 0 ≤ wE e)
    (μ : RecoveryRate) (cr : CompromiseRate) (E : Entropy) :
    0 < GT_RQ_weighted μ cr (g.phiTotal V Es wN wE : ℝ) E ∧
      GT_RQ_weighted μ cr (g.phiTotal V Es wN wE : ℝ) E < μ.val / E.val := by
  have hphi : (0 : ℝ) ≤ (g.phiTotal V Es wN wE : ℝ) := by
    exact_mod_cast g.phiTotal_nonneg V Es wN wE hN hE
  exact ⟨GT_RQ_weighted_pos μ cr hphi E, GT_RQ_weighted_finite μ cr hphi E⟩

/-- **The weighted form contains the edge-aware form on a real graph.** For any
    node `v` and edge `e`, unit weight on just those two turns `Φ` into
    `BC(v) + BC(e)` and recovers `GT_RQ_edge` at the graph's own centralities.
    The book's form takes `v` and `e` to be the maxima; that choice is the
    caller's and is not proved here. -/
theorem GT_RQ_weighted_singleton {n : ℕ} (g : FinDigraph n) (v : Fin n) (e : Fin n × Fin n)
    (μ : RecoveryRate) (cr : CompromiseRate) (E : Entropy) :
    GT_RQ_weighted μ cr (g.phiTotal {v} {e} (fun _ => 1) (fun _ => 1) : ℝ) E =
      GT_RQ_edge μ cr (g.bcOf v) (g.ebcOf e) E := by
  rw [← GT_RQ_weighted_eq_edge]
  congr 1
  simp [FinDigraph.phiTotal, FinDigraph.phiNode, FinDigraph.phiEdge,
    FinDigraph.weightedNodeCrit, FinDigraph.weightedEdgeCrit, FinDigraph.bcOf,
    FinDigraph.ebcOf]

/-- **Hardening on a real graph.** Lowering any ease-of-compromise weights, on
    nodes or edges, never lowers the graph's GT-RQ. -/
theorem GT_RQ_weighted_hardening {n : ℕ} (g : FinDigraph n)
    (V : Finset (Fin n)) (Es : Finset (Fin n × Fin n))
    {wN wN' : Fin n → ℚ} {wE wE' : (Fin n × Fin n) → ℚ}
    (hN : ∀ v, 0 ≤ wN' v) (hE : ∀ e, 0 ≤ wE' e)
    (hNle : ∀ v, wN' v ≤ wN v) (hEle : ∀ e, wE' e ≤ wE e)
    (μ : RecoveryRate) (cr : CompromiseRate) (E : Entropy) :
    GT_RQ_weighted μ cr (g.phiTotal V Es wN wE : ℝ) E ≤
      GT_RQ_weighted μ cr (g.phiTotal V Es wN' wE' : ℝ) E := by
  apply GT_RQ_weighted_antitone_phi
  · exact_mod_cast g.phiTotal_nonneg V Es wN' wE' hN hE
  · have : g.phiTotal V Es wN' wE' ≤ g.phiTotal V Es wN wE :=
      add_le_add
        (Finset.sum_le_sum fun v _ => g.weightedNodeCrit_mono v (hNle v))
        (Finset.sum_le_sum fun e _ => g.weightedEdgeCrit_mono e (hEle e))
    exact_mod_cast this

end GTSMDN.GTRQ
