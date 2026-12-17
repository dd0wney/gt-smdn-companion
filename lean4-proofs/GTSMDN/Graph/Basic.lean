/-
  GTSMDN.Graph.Basic
  Finite directed graphs with executable walk/path predicates

  The betweenness-centrality development (GTSMDN.Graph.PathCount,
  GTSMDN.Graph.Betweenness) is built over this representation rather than
  mathlib's `SimpleGraph` because the book's convention — matching
  graphdb's pkg/algorithms/centrality.go — is *directed* shortest paths,
  and because every definition here is Boolean/decidable: the spec doubles
  as the executable reference, so fixture facts are provable by `decide`
  and computable by `#eval` with no separate implementation to trust.
-/

import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Basic

namespace GTSMDN

/-- A finite directed graph on `n` vertices with executable adjacency. -/
structure FinDigraph (n : ℕ) where
  /-- Directed adjacency: `adj a b = true` iff there is an edge `a → b`. -/
  adj : Fin n → Fin n → Bool

namespace FinDigraph

variable {n : ℕ} (g : FinDigraph n)

/-- A nonempty vertex list with each consecutive pair joined by an edge. -/
def isWalk : List (Fin n) → Bool
  | [] => false
  | [_] => true
  | a :: b :: l => g.adj a b && isWalk (b :: l)

/-- A path from `s` to `t`: a walk with distinct vertices, starting at `s`
and ending at `t`. Distinctness loses no generality for shortest-path
counting (a shortest walk never repeats a vertex) and bounds the length by
`n`, which makes the brute-force enumeration in `PathCount` complete. -/
def isPathFromTo (s t : Fin n) (p : List (Fin n)) : Bool :=
  g.isWalk p && decide p.Nodup && p.head? == some s && p.getLast? == some t

/-- The directed edges traversed by a vertex list, in order. -/
def edgesOf (p : List (Fin n)) : List (Fin n × Fin n) :=
  p.zip p.tail

variable {g}

theorem isWalk_cons_cons {a b : Fin n} {l : List (Fin n)}
    (h : g.isWalk (a :: b :: l) = true) :
    g.adj a b = true ∧ g.isWalk (b :: l) = true := by
  simpa [isWalk, Bool.and_eq_true] using h

theorem isWalk_ne_nil {p : List (Fin n)} (h : g.isWalk p = true) : p ≠ [] := by
  intro hnil
  subst hnil
  simp [isWalk] at h

/-- Unfolds `isPathFromTo` into its four propositional components. -/
theorem isPathFromTo_props {s t : Fin n} {p : List (Fin n)}
    (h : g.isPathFromTo s t p = true) :
    g.isWalk p = true ∧ p.Nodup ∧ p.head? = some s ∧ p.getLast? = some t := by
  simp only [isPathFromTo, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- A path's vertex count never exceeds the vertex count of the graph —
the completeness bound for brute-force enumeration. -/
theorem length_le_of_isPathFromTo {s t : Fin n} {p : List (Fin n)}
    (h : g.isPathFromTo s t p = true) : p.length ≤ n := by
  simpa using (isPathFromTo_props h).2.1.length_le_card

end FinDigraph

end GTSMDN
