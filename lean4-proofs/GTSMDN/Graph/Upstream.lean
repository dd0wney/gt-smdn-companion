/-
  GTSMDN.Graph.Upstream
  Priority Flow on computed graphs: `σ(S_low → S_high) = 0` and `BC(e) = 0`

  `GTSMDN.PriorityFlow` proves the abstract theorem over an inductive
  reachability relation. The book (Chapter 6, Appendix D) phrases the result in
  betweenness terms: no shortest path runs from a lower- to a higher-priority
  system, and an edge the flow rule forbids carries no betweenness. This module
  proves both for the path counts and centralities actually computed from a
  `FinDigraph`, so the notation in the book denotes something checked.
-/

import GTSMDN.Graph.Betweenness
import GTSMDN.Graph.Recurrence

open GTSMDN
namespace GTSMDN.FinDigraph

variable {n : ℕ} (g : FinDigraph n)

/-- The Priority Flow rule on a finite graph: every edge runs strictly downhill
in priority. -/
def Downhill (prio : Fin n → ℤ) : Prop :=
  ∀ a b, g.adj a b = true → prio b < prio a

/-- Along any walk from `s` to `t`, priority does not rise. -/
theorem prio_le_of_walk {prio : Fin n → ℤ} (hd : g.Downhill prio) :
    ∀ {p : List (Fin n)} {s t : Fin n}, g.isWalk p = true →
      p.head? = some s → p.getLast? = some t → prio t ≤ prio s
  | [], _, _, hw, _, _ => absurd hw (by simp [isWalk])
  | [a], s, t, _, hs, ht => by
    simp only [List.head?_cons, Option.some.injEq] at hs
    simp only [List.getLast?_singleton, Option.some.injEq] at ht
    rw [← hs, ← ht]
  | a :: b :: l, s, t, hw, hs, ht => by
    simp only [List.head?_cons, Option.some.injEq] at hs
    subst hs
    obtain ⟨hab, hw'⟩ := isWalk_cons_cons hw
    have ih := prio_le_of_walk hd hw' rfl (by simpa using ht)
    exact ih.trans (hd a b hab).le

/-- **`σ(S_low → S_high) = 0`.** Under the flow rule there is no shortest path
from a lower-priority system to a higher-priority one. -/
theorem sigma_eq_zero_of_upstream {prio : Fin n → ℤ} (hd : g.Downhill prio)
    {low high : Fin n} (h : prio low < prio high) : g.sigma low high = 0 := by
  unfold sigma
  rw [List.length_eq_zero_iff, List.eq_nil_iff_forall_not_mem]
  intro p hp
  have hprops := isPathFromTo_props (g.isPathFromTo_of_mem_shortestPaths hp)
  exact absurd (g.prio_le_of_walk hd hprops.1 hprops.2.2.1 hprops.2.2.2) (not_le.mpr h)

/-- An upstream pair contributes nothing to any vertex's betweenness. -/
theorem pairDep_eq_zero_of_upstream {prio : Fin n → ℤ} (hd : g.Downhill prio)
    {low high : Fin n} (h : prio low < prio high) (v : Fin n) :
    g.pairDep low high v = 0 := by
  simp [pairDep, natRatio, g.sigma_eq_zero_of_upstream hd h]

/-- Every edge a walk traverses is an edge of the graph. -/
theorem adj_of_mem_edgesOf : ∀ {p : List (Fin n)} {a b : Fin n},
    g.isWalk p = true → (a, b) ∈ edgesOf p → g.adj a b = true
  | [], _, _, _, he => absurd he (by simp [edgesOf])
  | [_], _, _, _, he => absurd he (by simp [edgesOf])
  | x :: y :: l, a, b, hw, he => by
    obtain ⟨hxy, hw'⟩ := isWalk_cons_cons hw
    have he' : (a, b) = (x, y) ∨ (a, b) ∈ edgesOf (y :: l) := by
      simpa [edgesOf] using he
    rcases he' with h | h
    · cases h; exact hxy
    · exact adj_of_mem_edgesOf hw' h

/-- **A pair that is not an edge has zero edge betweenness.** -/
theorem ebcNorm_eq_zero_of_not_adj {a b : Fin n} (h : g.adj a b ≠ true) :
    g.ebcNorm (a, b) = 0 := by
  have hraw : g.ebcRaw (a, b) = 0 := by
    refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun t _ => ?_
    have hσ : g.sigmaEdge s t (a, b) = 0 := by
      unfold sigmaEdge
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro p hp hc
      have hprops := isPathFromTo_props (g.isPathFromTo_of_mem_shortestPaths hp)
      exact h (g.adj_of_mem_edgesOf hprops.1 (by simpa using hc))
    simp [edgeDep, natRatio, hσ]
  simp [ebcNorm, hraw]

/-- **`BC(S_low → S_high) = 0`**, equal priority included. The content is the flow
rule `hd`: it excludes the pair from the edge set, and a pair that is not an edge
carries no betweenness. On a graph that breaks the rule nothing is claimed. -/
theorem ebcNorm_eq_zero_of_upstream {prio : Fin n → ℤ} (hd : g.Downhill prio)
    {low high : Fin n} (h : prio low ≤ prio high) : g.ebcNorm (low, high) = 0 :=
  g.ebcNorm_eq_zero_of_not_adj fun hadj => absurd (hd low high hadj) (not_lt.mpr h)

end GTSMDN.FinDigraph
