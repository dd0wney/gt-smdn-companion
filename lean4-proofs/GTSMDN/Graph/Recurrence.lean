/-
  GTSMDN.Graph.Recurrence
  The shortest-path counting recurrence σ_s(w) = Σ_{v ∈ preds(w)} σ_s(v)

  This is the combinatorial heart of every Brandes-style BC implementation
  (graphdb's pkg/algorithms/centrality.go included): shortest-path counts
  propagate along BFS levels by summing over predecessors. Here it is
  proven against the enumeration spec of GTSMDN.Graph.PathCount via an
  explicit bijection: shortest `s → w` paths correspond one-to-one to
  pairs (predecessor `v` on the last level, shortest `s → v` path), by
  appending/removing the final edge. The verified BFS
  (GTSMDN.Graph.BFS) leans on this theorem for its correctness invariant.
-/

import GTSMDN.Graph.Walks
import Mathlib.Data.List.Dedup
import Mathlib.Data.Fintype.Basic

namespace GTSMDN.FinDigraph

variable {n : ℕ} {g : FinDigraph n}

/-! ### Path constructors and destructors -/

/-- Constructor form of `isPathFromTo`. -/
theorem isPathFromTo_intro {s t : Fin n} {p : List (Fin n)}
    (hw : g.isWalk p = true) (hnd : p.Nodup)
    (hh : p.head? = some s) (hl : p.getLast? = some t) :
    g.isPathFromTo s t p = true := by
  simp [isPathFromTo, hw, hnd, hh, hl]

/-- The one-vertex path gives `sdist s s = 1` (vertex-count convention). -/
theorem sdist_self (s : Fin n) : g.sdist s s = some 1 := by
  rw [sdist_eq_some_iff]
  refine ⟨⟨[s], ?_, rfl⟩, fun p hp => ?_⟩
  · simp [isPathFromTo, isWalk]
  · have hne := isWalk_ne_nil (isPathFromTo_props hp).1
    cases p with
    | nil => simp at hne
    | cons a l => simp

/-- Extending a path by one new vertex along an edge. -/
theorem path_concat {s v w : Fin n} {q : List (Fin n)}
    (hq : g.isPathFromTo s v q = true) (hadj : g.adj v w = true) (hw : w ∉ q) :
    g.isPathFromTo s w (q ++ [w]) = true := by
  obtain ⟨hwk, hnd, hh, hl⟩ := isPathFromTo_props hq
  rw [isWalk_iff_isChain] at hwk
  apply isPathFromTo_intro
  · rw [isWalk_iff_isChain]
    refine ⟨by simp, List.isChain_append.mpr ⟨hwk.2, by simp, ?_⟩⟩
    intro x hx y hy
    rw [hl] at hx
    simp only [Option.mem_def, Option.some.injEq] at hx
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    subst hx; subst hy
    exact hadj
  · rw [List.nodup_append]
    refine ⟨hnd, by simp, fun a ha b hb => ?_⟩
    simp only [List.mem_singleton] at hb
    subst hb
    exact fun h => hw (h ▸ ha)
  · rw [List.head?_append, hh]
    rfl
  · rw [List.getLast?_append]
    rfl

/-- Splitting the last edge off a path that is not a single vertex. -/
theorem path_eq_concat {s w : Fin n} {p : List (Fin n)}
    (hp : g.isPathFromTo s w p = true) (hsw : s ≠ w) :
    ∃ q v, p = q ++ [w] ∧ g.isPathFromTo s v q = true ∧
      g.adj v w = true ∧ w ∉ q := by
  obtain ⟨hwk, hnd, hh, hl⟩ := isPathFromTo_props hp
  obtain ⟨q, rfl⟩ := List.getLast?_eq_some_iff.mp hl
  have hqne : q ≠ [] := by
    rintro rfl
    simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hh
    exact hsw hh.symm
  obtain ⟨y, hy⟩ : ∃ y, q.head? = some y := by
    cases hq : q.head? with
    | none => exact absurd (List.head?_eq_none_iff.mp hq) hqne
    | some y => exact ⟨y, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, q.getLast? = some v := by
    cases hq : q.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp hq) hqne
    | some v => exact ⟨v, rfl⟩
  rw [isWalk_iff_isChain] at hwk
  have hch := List.isChain_append.mp hwk.2
  have hheads : q.head? = some s := by
    rw [List.head?_append, hy] at hh
    rw [hy]
    simpa using hh
  refine ⟨q, v, rfl, isPathFromTo_intro ?_ (hnd.sublist (List.prefix_append q [w]).sublist)
    hheads hv, ?_, ?_⟩
  · rw [isWalk_iff_isChain]
    exact ⟨hqne, hch.1⟩
  · exact hch.2.2 v (by simp [hv]) w (by simp)
  · intro hwq
    rw [List.nodup_append] at hnd
    exact hnd.2.2 w hwq w (by simp) rfl

/-- A vertex on a path is reached by a prefix of it (which is a path). -/
theorem exists_prefix_path_of_mem {s v w : Fin n} {q : List (Fin n)}
    (hq : g.isPathFromTo s v q = true) (hw : w ∈ q) :
    ∃ q', g.isPathFromTo s w q' = true ∧ q'.length ≤ q.length := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hw
  obtain ⟨hwk, hnd, hh, -⟩ := isPathFromTo_props hq
  rw [isWalk_iff_isChain] at hwk
  have hpre : (l₁ ++ [w]) <+: (l₁ ++ w :: l₂) := ⟨l₂, by simp⟩
  refine ⟨l₁ ++ [w], isPathFromTo_intro ?_ (hnd.sublist hpre.sublist) ?_ ?_, by simp⟩
  · rw [isWalk_iff_isChain]
    exact ⟨by simp, hwk.2.prefix hpre⟩
  · rw [List.head?_append] at hh ⊢
    simpa using hh
  · rw [List.getLast?_append]
    rfl

/-! ### Enumeration hygiene -/

theorem listsOfLen_nodup (k : ℕ) : (listsOfLen (n := n) k).Nodup := by
  induction k with
  | zero => simp [listsOfLen]
  | succ k ih =>
    rw [listsOfLen, List.nodup_flatMap]
    refine ⟨fun l _ => (List.nodup_finRange n).map fun a b hab => ?_, ?_⟩
    · injection hab
    · refine ih.imp fun {l l'} hne => ?_
      intro p hp hp'
      rw [List.mem_map] at hp hp'
      obtain ⟨a, -, rfl⟩ := hp
      obtain ⟨b, -, heq⟩ := hp'
      injection heq with _ htail
      exact hne htail.symm

theorem allPaths_nodup (s t : Fin n) : (g.allPaths s t).Nodup := by
  unfold allPaths
  apply List.Nodup.filter
  rw [List.nodup_flatMap]
  refine ⟨fun k _ => listsOfLen_nodup k, List.nodup_range.imp fun {k k'} hne => ?_⟩
  intro p hp hp'
  rw [mem_listsOfLen] at hp hp'
  exact hne (hp ▸ hp')

theorem shortestPaths_nodup (s t : Fin n) : (g.shortestPaths s t).Nodup := by
  unfold shortestPaths
  cases g.sdist s t with
  | none => simp
  | some d => exact (allPaths_nodup s t).filter _

/-- Members of `shortestPaths` are paths (no distance hypothesis needed). -/
theorem isPathFromTo_of_mem_shortestPaths {s t : Fin n} {p : List (Fin n)}
    (h : p ∈ g.shortestPaths s t) : g.isPathFromTo s t p = true := by
  unfold shortestPaths at h
  cases hsd : g.sdist s t with
  | none => rw [hsd] at h; simp at h
  | some d =>
    rw [hsd] at h
    exact (mem_allPaths (g := g)).mp (List.mem_filter.mp h).1

/-- Membership in `shortestPaths` given the distance. -/
theorem mem_shortestPaths_iff {s t : Fin n} {d : ℕ} (h : g.sdist s t = some d)
    {p : List (Fin n)} :
    p ∈ g.shortestPaths s t ↔ g.isPathFromTo s t p = true ∧ p.length = d := by
  unfold shortestPaths
  rw [h]
  simp [List.mem_filter, mem_allPaths (g := g)]

/-! ### Predecessor distances -/

/-- If `w` sits at distance `d+1` and a length-`d` path reaches `v` with an
edge `v → w`, then `v` sits at distance exactly `d`: any shorter route to
`v` would shortcut to `w` (directly if it avoids `w`, via its prefix if
not), contradicting minimality. -/
theorem sdist_pred_of_shortest {s v w : Fin n} {q : List (Fin n)} {d : ℕ}
    (hsw : g.sdist s w = some (d + 1))
    (hq : g.isPathFromTo s v q = true) (hqlen : q.length = d)
    (hadj : g.adj v w = true) : g.sdist s v = some d := by
  obtain ⟨dv, hdv, hdvle⟩ := sdist_le_of_path hq
  rw [hqlen] at hdvle
  rcases Nat.lt_or_ge dv d with hlt | hge
  · exfalso
    obtain ⟨⟨q', hq', hq'len⟩, -⟩ := sdist_eq_some_iff.mp hdv
    by_cases hwq : w ∈ q'
    · obtain ⟨q'', hq'', hq''len⟩ := exists_prefix_path_of_mem hq' hwq
      have hmin := (sdist_eq_some_iff.mp hsw).2 q'' hq''
      omega
    · have hcat := path_concat hq' hadj hwq
      have hmin := (sdist_eq_some_iff.mp hsw).2 _ hcat
      simp only [List.length_append, List.length_cons, List.length_nil] at hmin
      omega
  · rw [le_antisymm hdvle hge] at hdv
    exact hdv

/-- Appending the final edge to a shortest `s → v` path yields a shortest
`s → w` path when `v` sits one level below `w`. -/
theorem concat_mem_shortestPaths {s v w : Fin n} {q : List (Fin n)} {d : ℕ}
    (hsw : g.sdist s w = some (d + 1)) (hsv : g.sdist s v = some d)
    (hadj : g.adj v w = true) (hq : q ∈ g.shortestPaths s v) :
    q ++ [w] ∈ g.shortestPaths s w := by
  rw [mem_shortestPaths_iff hsv] at hq
  obtain ⟨hq, hqlen⟩ := hq
  have hwq : w ∉ q := by
    intro hwq
    obtain ⟨q', hq', hq'len⟩ := exists_prefix_path_of_mem hq hwq
    have hmin := (sdist_eq_some_iff.mp hsw).2 q' hq'
    omega
  rw [mem_shortestPaths_iff hsw]
  exact ⟨path_concat hq hadj hwq, by simp [hqlen]⟩

/-! ### The recurrence -/

/-- Shortest-path predecessors of `w` (from source `s`) on level `d`:
in-neighbours of `w` at distance exactly `d`. -/
def preds (g : FinDigraph n) (s w : Fin n) (d : ℕ) : List (Fin n) :=
  (List.finRange n).filter (fun v => g.adj v w && (g.sdist s v == some d))

theorem mem_preds {s w v : Fin n} {d : ℕ} :
    v ∈ g.preds s w d ↔ g.adj v w = true ∧ g.sdist s v = some d := by
  simp [preds, List.mem_filter, List.mem_finRange]

/-- **The σ-recurrence** (Brandes Lemma 3, against the enumeration spec):
the number of shortest `s → w` paths is the sum of the counts over the
shortest-path predecessors of `w`. This is the equation every Brandes
implementation iterates; here it is a theorem about actual path sets. -/
theorem sigma_eq_sum_preds {s w : Fin n} {d : ℕ} (hd : 1 ≤ d)
    (hsw : g.sdist s w = some (d + 1)) :
    g.sigma s w = ((g.preds s w d).map (fun v => g.sigma s v)).sum := by
  have hsnw : s ≠ w := by
    rintro rfl
    rw [sdist_self s] at hsw
    injection hsw with h
    omega
  -- the bijection target: predecessor paths with the last edge appended
  set L := (g.preds s w d).flatMap
    (fun v => (g.shortestPaths s v).map (· ++ [w])) with hL
  have hmem : ∀ p, p ∈ L ↔ p ∈ g.shortestPaths s w := by
    intro p
    rw [hL, List.mem_flatMap]
    constructor
    · rintro ⟨v, hv, hp⟩
      rw [List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hadj, hsv⟩ := mem_preds.mp hv
      exact concat_mem_shortestPaths hsw hsv hadj hq
    · intro hp
      have hsp := (mem_shortestPaths_iff hsw).mp hp
      obtain ⟨hpath, hplen⟩ := hsp
      obtain ⟨q, v, rfl, hq, hadj, hwq⟩ := path_eq_concat hpath hsnw
      have hqlen : q.length = d := by
        simp only [List.length_append, List.length_cons, List.length_nil] at hplen
        omega
      have hsv := sdist_pred_of_shortest hsw hq hqlen hadj
      refine ⟨v, mem_preds.mpr ⟨hadj, hsv⟩, ?_⟩
      rw [List.mem_map]
      exact ⟨q, (mem_shortestPaths_iff hsv).mpr ⟨hq, hqlen⟩, rfl⟩
  have hLnodup : L.Nodup := by
    rw [hL, List.nodup_flatMap]
    constructor
    · intro v _
      exact (shortestPaths_nodup s v).map fun a b hab => List.append_cancel_right hab
    · have hnd : (g.preds s w d).Nodup := (List.nodup_finRange n).filter _
      refine hnd.imp fun {v v'} hne => ?_
      intro p hp hp'
      rw [List.mem_map] at hp hp'
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨q', hq', heq⟩ := hp'
      have hqq' : q' = q := List.append_cancel_right heq
      subst hqq'
      have h₁ := (isPathFromTo_props (isPathFromTo_of_mem_shortestPaths hq)).2.2.2
      have h₂ := (isPathFromTo_props (isPathFromTo_of_mem_shortestPaths hq')).2.2.2
      rw [h₁] at h₂
      injection h₂ with h₂
      exact hne h₂
  have hperm : (g.shortestPaths s w).Perm L :=
    List.perm_of_nodup_nodup_toFinset_eq (shortestPaths_nodup s w) hLnodup
      (Finset.ext fun p => by
        simp only [List.mem_toFinset]
        exact (hmem p).symm)
  show (g.shortestPaths s w).length = _
  rw [hperm.length_eq, hL, List.length_flatMap]
  simp only [List.length_map]
  rfl

end GTSMDN.FinDigraph
