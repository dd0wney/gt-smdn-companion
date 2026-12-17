/-
  GTSMDN.Graph.FastBC
  Betweenness centrality from BFS queries alone, proven equal to the spec

  `bcNorm` (GTSMDN.Graph.Betweenness) is exact but enumerates every path —
  exponential, unusable beyond fixture-sized graphs. This module replaces
  the enumeration with the verified BFS (GTSMDN.Graph.BFS) through the
  split identity (GTSMDN.Graph.Split):

    σ_st(v) = σ_sv · σ_vt   when the BFS levels add up, else 0.

  `sigmaThroughFast`, `pairDepFast`, `bcRawFast` and `bcNormFast` are
  polynomial-time, and each is proven equal to its spec counterpart **on
  every input** (`bcNormFast_eq`), so the fast BC inherits the proven
  [0,1] bounds and can run on the book's ~50-node OT models where the
  spec cannot.
-/

import GTSMDN.Graph.Split
import GTSMDN.Graph.BFS
import GTSMDN.Graph.Betweenness

namespace GTSMDN.FinDigraph

variable {n : ℕ} (g : FinDigraph n)

/-- σ_st(v) from BFS queries alone, via the split identity: count the
through-paths as a product of one-leg counts when `v` sits on a shortest
route, and as 0 otherwise. -/
def sigmaThroughFast (s t v : Fin n) : ℕ :=
  match g.sdistFast s t, g.sdistFast s v, g.sdistFast v t with
  | some d, some dv, some dt =>
    if dv + dt = d + 1 then g.sigmaFast s v * g.sigmaFast v t else 0
  | _, _, _ => 0

variable {g}

/-- **The fast through-count agrees with the spec on every input.** -/
theorem sigmaThroughFast_eq (s t v : Fin n) :
    g.sigmaThroughFast s t v = g.sigmaThrough s t v := by
  unfold sigmaThroughFast
  simp only [sdistFast_eq, sigmaFast_eq]
  cases hst : g.sdist s t with
  | none =>
    show 0 = g.sigmaThrough s t v
    exact (sigmaThrough_eq_zero_of_sdist_none hst).symm
  | some d =>
    cases hsv : g.sdist s v with
    | none =>
      show 0 = g.sigmaThrough s t v
      symm
      by_contra hne
      obtain ⟨dv, dt, hdv, -, -⟩ := split_levels_of_sigmaThrough_ne_zero hst hne
      simp [hsv] at hdv
    | some dv =>
      cases hvt : g.sdist v t with
      | none =>
        show 0 = g.sigmaThrough s t v
        symm
        by_contra hne
        obtain ⟨dv', dt, -, hdt, -⟩ := split_levels_of_sigmaThrough_ne_zero hst hne
        simp [hvt] at hdt
      | some dt =>
        show (if dv + dt = d + 1 then g.sigma s v * g.sigma v t else 0) =
          g.sigmaThrough s t v
        by_cases hsum : dv + dt = d + 1
        · rw [if_pos hsum, sigmaThrough_eq_mul hst hsv hvt hsum]
        · rw [if_neg hsum]
          symm
          by_contra hne
          obtain ⟨dv', dt', hdv', hdt', hsum'⟩ :=
            split_levels_of_sigmaThrough_ne_zero hst hne
          rw [hsv] at hdv'
          rw [hvt] at hdt'
          injection hdv' with hdv'
          injection hdt' with hdt'
          omega

variable (g)

/-- Pair dependency from BFS queries alone (see `pairDep`). -/
def pairDepFast (s t v : Fin n) : ℚ :=
  natRatio (g.sigmaThroughFast s t v) (g.sigmaFast s t)

/-- Raw node betweenness from BFS queries alone (see `bcRaw`). -/
def bcRawFast (v : Fin n) : ℚ :=
  ∑ s ∈ Finset.univ.erase v, ∑ t ∈ (Finset.univ.erase v).erase s,
    g.pairDepFast s t v

/-- Normalized node betweenness from BFS queries alone (see `bcNorm`). -/
def bcNormFast (v : Fin n) : ℚ :=
  if 2 < n then g.bcRawFast v / (((n - 1) * (n - 2) : ℕ) : ℚ)
  else g.bcRawFast v

variable {g}

theorem pairDepFast_eq (s t v : Fin n) :
    g.pairDepFast s t v = g.pairDep s t v := by
  unfold pairDepFast pairDep
  rw [sigmaThroughFast_eq, sigmaFast_eq]

theorem bcRawFast_eq (v : Fin n) : g.bcRawFast v = g.bcRaw v :=
  Finset.sum_congr rfl fun s _ =>
    Finset.sum_congr rfl fun t _ => pairDepFast_eq s t v

/-- **The fast normalized BC agrees with the spec on every input** — so
the proven [0,1] bounds (`bcNorm_nonneg`, `bcNorm_le_one`) transfer to
the polynomial-time computation, and concrete centralities on the book's
OT models can be produced by a formally verified algorithm. -/
theorem bcNormFast_eq (v : Fin n) : g.bcNormFast v = g.bcNorm v := by
  unfold bcNormFast bcNorm
  rw [bcRawFast_eq]

/-! ### Edge betweenness, fast -/

variable (g)

/-- σ_st(e) from BFS queries alone, via the edge split identity. -/
def sigmaEdgeFast (s t : Fin n) (e : Fin n × Fin n) : ℕ :=
  if g.adj e.1 e.2 = true then
    match g.sdistFast s t, g.sdistFast s e.1, g.sdistFast e.2 t with
    | some d, some da, some db =>
      if da + db = d then g.sigmaFast s e.1 * g.sigmaFast e.2 t else 0
    | _, _, _ => 0
  else 0

variable {g}

/-- **The fast edge through-count agrees with the spec on every input.** -/
theorem sigmaEdgeFast_eq (s t : Fin n) (e : Fin n × Fin n) :
    g.sigmaEdgeFast s t e = g.sigmaEdge s t e := by
  obtain ⟨a, b⟩ := e
  unfold sigmaEdgeFast
  dsimp only
  simp only [sdistFast_eq, sigmaFast_eq]
  by_cases hadj : g.adj a b = true
  · rw [if_pos hadj]
    cases hst : g.sdist s t with
    | none =>
      show 0 = g.sigmaEdge s t (a, b)
      exact (sigmaEdge_eq_zero_of_sdist_none hst).symm
    | some d =>
      cases hsa : g.sdist s a with
      | none =>
        show 0 = g.sigmaEdge s t (a, b)
        symm
        by_contra hne
        obtain ⟨-, d', da, db, -, hda, -, -⟩ :=
          split_levels_of_sigmaEdge_ne_zero hne
        simp [hsa] at hda
      | some da =>
        cases hbt : g.sdist b t with
        | none =>
          show 0 = g.sigmaEdge s t (a, b)
          symm
          by_contra hne
          obtain ⟨-, d', da', db, -, -, hdb, -⟩ :=
            split_levels_of_sigmaEdge_ne_zero hne
          simp [hbt] at hdb
        | some db =>
          show (if da + db = d then g.sigma s a * g.sigma b t else 0) =
            g.sigmaEdge s t (a, b)
          by_cases hsum : da + db = d
          · rw [if_pos hsum, sigmaEdge_eq_mul hst hsa hbt hsum hadj]
          · rw [if_neg hsum]
            symm
            by_contra hne
            obtain ⟨-, d', da', db', hst', hda', hdb', hsum'⟩ :=
              split_levels_of_sigmaEdge_ne_zero hne
            rw [hst] at hst'
            rw [hsa] at hda'
            rw [hbt] at hdb'
            injection hst' with hst'
            injection hda' with hda'
            injection hdb' with hdb'
            omega
  · rw [if_neg hadj]
    symm
    by_contra hne
    exact hadj (split_levels_of_sigmaEdge_ne_zero hne).1

variable (g)

/-- Edge pair dependency from BFS queries alone (see `edgeDep`). -/
def edgeDepFast (s t : Fin n) (e : Fin n × Fin n) : ℚ :=
  natRatio (g.sigmaEdgeFast s t e) (g.sigmaFast s t)

/-- Raw edge betweenness from BFS queries alone (see `ebcRaw`). -/
def ebcRawFast (e : Fin n × Fin n) : ℚ :=
  ∑ s : Fin n, ∑ t ∈ Finset.univ.erase s, g.edgeDepFast s t e

/-- Normalized edge betweenness from BFS queries alone (see `ebcNorm`). -/
def ebcNormFast (e : Fin n × Fin n) : ℚ :=
  if 1 < n then g.ebcRawFast e / ((n * (n - 1) : ℕ) : ℚ)
  else g.ebcRawFast e

variable {g}

theorem edgeDepFast_eq (s t : Fin n) (e : Fin n × Fin n) :
    g.edgeDepFast s t e = g.edgeDep s t e := by
  unfold edgeDepFast edgeDep
  rw [sigmaEdgeFast_eq, sigmaFast_eq]

theorem ebcRawFast_eq (e : Fin n × Fin n) : g.ebcRawFast e = g.ebcRaw e :=
  Finset.sum_congr rfl fun s _ =>
    Finset.sum_congr rfl fun t _ => edgeDepFast_eq s t e

/-- **The fast normalized edge BC agrees with the spec on every input.** -/
theorem ebcNormFast_eq (e : Fin n × Fin n) : g.ebcNormFast e = g.ebcNorm e := by
  unfold ebcNormFast ebcNorm
  rw [ebcRawFast_eq]

end GTSMDN.FinDigraph
