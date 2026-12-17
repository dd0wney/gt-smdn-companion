/-
  GTSMDN.Graph.Walks
  Walk calculus: the splice lemma and walk-to-path extraction

  The Phase-1 path-counting spec (GTSMDN.Graph.PathCount) counts
  vertex-distinct paths and never needed the classical "shortest walks are
  paths" argument. The verified BFS development (GTSMDN.Graph.BFS) does:
  proving the σ-recurrence requires turning concatenated walks back into
  paths. This module provides that machinery:

  * `isWalk_iff_isChain` — bridge to mathlib's `List.IsChain` API,
  * `isWalk_splice`      — cutting a walk between two occurrences of the
                           same vertex leaves a (strictly shorter) walk,
  * `exists_path_le_of_walk` — every walk contains a path between the same
                           endpoints of no greater length,
  * `sdist_le_of_walk`   — hence any walk bounds the shortest-path length.
-/

import GTSMDN.Graph.PathCount
import Mathlib.Data.List.Chain

namespace GTSMDN.FinDigraph

variable {n : ℕ} {g : FinDigraph n}

/-- `isWalk` in terms of mathlib's `List.IsChain`. -/
theorem isWalk_iff_isChain {p : List (Fin n)} :
    g.isWalk p = true ↔ p ≠ [] ∧ List.IsChain (fun a b => g.adj a b = true) p := by
  induction p with
  | nil => simp [isWalk]
  | cons a l ih =>
    cases l with
    | nil => simp [isWalk]
    | cons b l' =>
      simp only [isWalk, Bool.and_eq_true, List.isChain_cons_cons, ih]
      constructor
      · rintro ⟨hadj, -, hch⟩
        exact ⟨by simp, hadj, hch⟩
      · rintro ⟨-, hadj, hch⟩
        exact ⟨hadj, by simp, hch⟩

/-- A duplicated element splits a list as `l₁ ++ v :: l₂ ++ v :: l₃`. -/
theorem exists_dup_decomp {p : List (Fin n)} (h : ¬ p.Nodup) :
    ∃ (v : Fin n) (l₁ l₂ l₃ : List (Fin n)), p = l₁ ++ v :: l₂ ++ v :: l₃ := by
  induction p with
  | nil => simp at h
  | cons a l ih =>
    by_cases ha : a ∈ l
    · obtain ⟨l₂, l₃, rfl⟩ := List.append_of_mem ha
      exact ⟨a, [], l₂, l₃, rfl⟩
    · have hl : ¬ l.Nodup := fun hnd => h (List.nodup_cons.mpr ⟨ha, hnd⟩)
      obtain ⟨v, l₁, l₂, l₃, rfl⟩ := ih hl
      exact ⟨v, a :: l₁, l₂, l₃, rfl⟩

/-- **Splice lemma.** Cutting a walk between two occurrences of `v` leaves
a walk with the same endpoints. -/
theorem isWalk_splice {v : Fin n} {l₁ l₂ l₃ : List (Fin n)}
    (h : g.isWalk (l₁ ++ v :: l₂ ++ v :: l₃) = true) :
    g.isWalk (l₁ ++ v :: l₃) = true ∧
    (l₁ ++ v :: l₃).head? = (l₁ ++ v :: l₂ ++ v :: l₃).head? ∧
    (l₁ ++ v :: l₃).getLast? = (l₁ ++ v :: l₂ ++ v :: l₃).getLast? := by
  rw [isWalk_iff_isChain] at h
  obtain ⟨-, hch⟩ := h
  -- `l₁ ++ v :: l₂ ++ v :: l₃` groups as `(l₁ ++ v :: l₂) ++ (v :: l₃)`
  rw [List.isChain_append] at hch
  obtain ⟨hch₁, hch₂, -⟩ := hch
  have hseam₁ := (List.isChain_append.mp hch₁).2.2
  refine ⟨?_, ?_, ?_⟩
  · rw [isWalk_iff_isChain]
    refine ⟨by simp, List.isChain_append.mpr ⟨hch₁.left_of_append, hch₂, ?_⟩⟩
    intro x hx y hy
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    subst hy
    exact hseam₁ x hx v (by simp)
  · simp [List.head?_append]
  · rw [List.getLast?_append, List.getLast?_append]
    cases hlast : (v :: l₃ : List (Fin n)).getLast? with
    | none => simp at hlast
    | some x => simp

/-- Fuel-indexed walk-to-path extraction. -/
private theorem exists_path_le_of_walk_aux (N : ℕ) :
    ∀ {p : List (Fin n)} {s t : Fin n}, p.length ≤ N →
      g.isWalk p = true → p.head? = some s → p.getLast? = some t →
      ∃ q, g.isPathFromTo s t q = true ∧ q.length ≤ p.length := by
  induction N with
  | zero =>
    intro p s t hlen hw _ _
    have hne := isWalk_ne_nil hw
    cases p with
    | nil => simp at hne
    | cons a l => simp at hlen
  | succ N ih =>
    intro p s t hlen hw hh hl
    by_cases hnd : p.Nodup
    · exact ⟨p, by simp [isPathFromTo, hw, hnd, hh, hl], le_refl _⟩
    · obtain ⟨v, l₁, l₂, l₃, rfl⟩ := exists_dup_decomp hnd
      obtain ⟨hw', hh', hl'⟩ := isWalk_splice hw
      have hshort : (l₁ ++ v :: l₃).length < (l₁ ++ v :: l₂ ++ v :: l₃).length := by
        simp only [List.length_append, List.length_cons]
        omega
      obtain ⟨q, hq, hqlen⟩ :=
        ih (Nat.le_of_lt_succ (lt_of_lt_of_le hshort hlen)) hw'
          (hh'.trans hh) (hl'.trans hl)
      exact ⟨q, hq, le_trans hqlen (le_of_lt hshort)⟩

/-- **Walk-to-path extraction.** Every walk from `s` to `t` contains a
vertex-distinct path from `s` to `t` of no greater length, so counting
only paths (as `PathCount` does) loses no shortest-distance information. -/
theorem exists_path_le_of_walk {p : List (Fin n)} {s t : Fin n}
    (hw : g.isWalk p = true) (hh : p.head? = some s) (hl : p.getLast? = some t) :
    ∃ q, g.isPathFromTo s t q = true ∧ q.length ≤ p.length :=
  exists_path_le_of_walk_aux p.length (le_refl _) hw hh hl

/-- `sdist` characterisation: `some d` means a path of (vertex-)length `d`
exists and none is shorter. -/
theorem sdist_eq_some_iff {s t : Fin n} {d : ℕ} :
    g.sdist s t = some d ↔
      (∃ p, g.isPathFromTo s t p = true ∧ p.length = d) ∧
      (∀ p, g.isPathFromTo s t p = true → d ≤ p.length) := by
  unfold sdist
  rw [List.min?_eq_some_iff]
  constructor
  · rintro ⟨hmem, hmin⟩
    rw [List.mem_map] at hmem
    obtain ⟨p, hp, rfl⟩ := hmem
    refine ⟨⟨p, (mem_allPaths (g := g)).mp hp, rfl⟩, fun q hq => ?_⟩
    exact hmin _ (List.mem_map_of_mem ((mem_allPaths (g := g)).mpr hq))
  · rintro ⟨⟨p, hp, rfl⟩, hmin⟩
    refine ⟨List.mem_map_of_mem ((mem_allPaths (g := g)).mpr hp), ?_⟩
    intro len hlen
    rw [List.mem_map] at hlen
    obtain ⟨q, hq, rfl⟩ := hlen
    exact hmin _ ((mem_allPaths (g := g)).mp hq)

/-- A path witnesses that `sdist` is defined and bounded by its length. -/
theorem sdist_le_of_path {p : List (Fin n)} {s t : Fin n}
    (hp : g.isPathFromTo s t p = true) :
    ∃ d, g.sdist s t = some d ∧ d ≤ p.length := by
  cases hd : g.sdist s t with
  | none =>
    exfalso
    unfold sdist at hd
    rw [List.min?_eq_none_iff, List.map_eq_nil_iff] at hd
    have hmem := (mem_allPaths (g := g)).mpr hp
    simp [hd] at hmem
  | some d =>
    exact ⟨d, rfl, (sdist_eq_some_iff.mp hd).2 p hp⟩

/-- **Any walk bounds the shortest-path length.** -/
theorem sdist_le_of_walk {p : List (Fin n)} {s t : Fin n}
    (hw : g.isWalk p = true) (hh : p.head? = some s) (hl : p.getLast? = some t) :
    ∃ d, g.sdist s t = some d ∧ d ≤ p.length := by
  obtain ⟨q, hq, hqlen⟩ := exists_path_le_of_walk hw hh hl
  obtain ⟨d, hd, hdq⟩ := sdist_le_of_path hq
  exact ⟨d, hd, le_trans hdq hqlen⟩

end GTSMDN.FinDigraph
