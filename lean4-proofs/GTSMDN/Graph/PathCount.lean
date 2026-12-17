/-
  GTSMDN.Graph.PathCount
  Shortest-path counting (σ_st, σ_st(v), σ_st(e)) by complete enumeration

  σ_st is defined as the *cardinality of an explicitly enumerated list of
  shortest paths*: every vertex list of length ≤ n is generated and filtered
  by the executable path predicate, then by minimal length. The definition
  is therefore simultaneously the textbook spec ("count the shortest s–t
  paths") and an executable reference — exponential, but instant on
  fixture-sized graphs, and with no separate implementation to verify.

  Completeness of the enumeration rests on `length_le_of_isPathFromTo`:
  paths are vertex-distinct, so no path on `n` vertices is longer than `n`.
  Restricting to vertex-distinct paths loses nothing: a shortest walk never
  repeats a vertex (splicing out the cycle would shorten it), so geodesics
  are exactly the objects enumerated here.
-/

import GTSMDN.Graph.Basic

namespace GTSMDN.FinDigraph

variable {n : ℕ} (g : FinDigraph n)

/-- All vertex lists of length `k` over `Fin n`. -/
def listsOfLen : ℕ → List (List (Fin n))
  | 0 => [[]]
  | k + 1 => (listsOfLen k).flatMap fun l => (List.finRange n).map (· :: l)

theorem mem_listsOfLen {k : ℕ} {l : List (Fin n)} :
    l ∈ listsOfLen (n := n) k ↔ l.length = k := by
  induction k generalizing l with
  | zero => simp [listsOfLen, List.length_eq_zero_iff]
  | succ k ih =>
    constructor
    · intro hl
      simp only [listsOfLen, List.mem_flatMap, List.mem_map] at hl
      obtain ⟨l', hl', v, -, rfl⟩ := hl
      simp [ih.mp hl']
    · intro hl
      cases l with
      | nil => simp at hl
      | cons v l' =>
        simp only [listsOfLen, List.mem_flatMap, List.mem_map]
        exact ⟨l', ih.mpr (by simpa using hl), v, List.mem_finRange v, rfl⟩

/-- All directed paths from `s` to `t` (complete by the nodup length bound). -/
def allPaths (s t : Fin n) : List (List (Fin n)) :=
  ((List.range (n + 1)).flatMap listsOfLen).filter (g.isPathFromTo s t)

theorem mem_allPaths {s t : Fin n} {p : List (Fin n)} :
    p ∈ g.allPaths s t ↔ g.isPathFromTo s t p = true := by
  simp only [allPaths, List.mem_filter, List.mem_flatMap, mem_listsOfLen,
    List.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨⟨p.length, Nat.lt_succ_of_le (length_le_of_isPathFromTo h), rfl⟩, h⟩

/-- Vertex count of a shortest `s → t` path, or `none` if `t` is
unreachable from `s`. (Hop distance is this minus one.) -/
def sdist (s t : Fin n) : Option ℕ :=
  ((g.allPaths s t).map List.length).min?

/-- The shortest `s → t` paths: all paths of minimal length. -/
def shortestPaths (s t : Fin n) : List (List (Fin n)) :=
  match g.sdist s t with
  | none => []
  | some d => (g.allPaths s t).filter (·.length == d)

/-- σ_st: the number of shortest `s → t` paths. -/
def sigma (s t : Fin n) : ℕ :=
  (g.shortestPaths s t).length

/-- σ_st(v): the number of shortest `s → t` paths passing through `v`. -/
def sigmaThrough (s t v : Fin n) : ℕ :=
  ((g.shortestPaths s t).filter (·.contains v)).length

/-- σ_st(e): the number of shortest `s → t` paths traversing edge `e`. -/
def sigmaEdge (s t : Fin n) (e : Fin n × Fin n) : ℕ :=
  ((g.shortestPaths s t).filter (fun p => (edgesOf p).contains e)).length

/-- The hypothesis `PathInfo.h_through_le` of
`GTSMDN.BetweennessCentrality`, now a theorem about actual path counts:
no more shortest paths pass through `v` than exist. -/
theorem sigmaThrough_le_sigma (s t v : Fin n) :
    g.sigmaThrough s t v ≤ g.sigma s t :=
  List.length_filter_le _ _

/-- Edge analogue: no more shortest paths traverse `e` than exist. -/
theorem sigmaEdge_le_sigma (s t : Fin n) (e : Fin n × Fin n) :
    g.sigmaEdge s t e ≤ g.sigma s t :=
  List.length_filter_le _ _

end GTSMDN.FinDigraph
