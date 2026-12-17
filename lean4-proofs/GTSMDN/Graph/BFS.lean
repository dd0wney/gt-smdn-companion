/-
  GTSMDN.Graph.BFS
  Verified breadth-first σ computation

  The enumeration spec of `PathCount` is exponential; this module provides
  the polynomial replacement: level-synchronised BFS that carries
  shortest-path counts along the σ-recurrence, exactly as Brandes-style
  implementations (graphdb's centrality.go included) do. The payoff
  theorems `sdistFast_eq` and `sigmaFast_eq` prove the fast computation
  agrees with the spec on every input, so `#eval`-scale graphs (the
  ~50-node OT models) get spec-faithful distances and path counts.

  The correctness invariant (`bfs_invariant`): after `k` steps the
  frontier holds exactly the vertices at distance `k+1` (vertex-count
  convention), each paired with its true σ, and `seen` holds exactly the
  vertices at distance ≤ k+1. The σ values propagate by
  `sigma_eq_sum_preds`, the machine-checked recurrence.
-/

import GTSMDN.Graph.Recurrence
import Mathlib.Logic.Function.Iterate
import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace GTSMDN.FinDigraph

variable {n : ℕ} {g : FinDigraph n}

/-! ### Small spec consequences -/

theorem sdist_pos {s t : Fin n} {d : ℕ} (h : g.sdist s t = some d) : 1 ≤ d := by
  obtain ⟨⟨p, hp, rfl⟩, -⟩ := sdist_eq_some_iff.mp h
  have hne := isWalk_ne_nil (isPathFromTo_props hp).1
  cases p with
  | nil => simp at hne
  | cons a l => simp

theorem sdist_le_card {s t : Fin n} {d : ℕ} (h : g.sdist s t = some d) : d ≤ n := by
  obtain ⟨⟨p, hp, rfl⟩, -⟩ := sdist_eq_some_iff.mp h
  exact length_le_of_isPathFromTo hp

theorem eq_of_sdist_eq_one {s w : Fin n} (h : g.sdist s w = some 1) : w = s := by
  obtain ⟨⟨p, hp, hlen⟩, -⟩ := sdist_eq_some_iff.mp h
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hlen
  obtain ⟨-, -, hh, hl⟩ := isPathFromTo_props hp
  simp only [List.head?_cons, Option.some.injEq] at hh
  simp only [List.getLast?_singleton, Option.some.injEq] at hl
  rw [← hl, hh]

theorem sigma_self (s : Fin n) : g.sigma s s = 1 := by
  have hperm : (g.shortestPaths s s).Perm [[s]] := by
    apply List.perm_of_nodup_nodup_toFinset_eq (shortestPaths_nodup s s) (by simp)
    apply Finset.ext
    intro p
    simp only [List.mem_toFinset, List.mem_singleton]
    rw [mem_shortestPaths_iff (sdist_self s)]
    constructor
    · rintro ⟨hp, hlen⟩
      obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hlen
      obtain ⟨-, -, hh, -⟩ := isPathFromTo_props hp
      simp only [List.head?_cons, Option.some.injEq] at hh
      rw [hh]
    · rintro rfl
      exact ⟨by simp [isPathFromTo, isWalk], rfl⟩
  simpa [sigma] using hperm.length_eq

theorem sigma_eq_zero_of_sdist_none {s t : Fin n} (h : g.sdist s t = none) :
    g.sigma s t = 0 := by
  simp [sigma, shortestPaths, h]

/-! ### The algorithm -/

/-- BFS state: all discovered vertices plus the current level, each level
vertex paired with its shortest-path count. -/
structure BFSState (n : ℕ) where
  /-- Every vertex discovered so far (all levels). -/
  seen : List (Fin n)
  /-- The current level with σ counts. -/
  frontier : List (Fin n × ℕ)

/-- One level-synchronised step: the next level consists of undiscovered
out-neighbours of the frontier, each receiving the sum of the σ counts of
its in-neighbours on the frontier (the σ-recurrence, operationally). -/
def bfsStep (g : FinDigraph n) (st : BFSState n) : BFSState n :=
  let next := ((List.finRange n).filter (fun w =>
      !decide (w ∈ st.seen) && st.frontier.any (fun vc => g.adj vc.1 w))).map
    (fun w => (w, ((st.frontier.filter (fun vc => g.adj vc.1 w)).map (·.2)).sum))
  { seen := st.seen ++ next.map (·.1), frontier := next }

/-- Initial state: the source alone, with σ = 1. -/
def bfsStart (s : Fin n) : BFSState n :=
  ⟨[s], [(s, 1)]⟩

/-- The BFS state after `k` steps (frontier = level `k`). -/
def bfsIter (g : FinDigraph n) (s : Fin n) (k : ℕ) : BFSState n :=
  (g.bfsStep)^[k] (bfsStart s)

/-! ### The invariant -/

/-- **BFS correctness invariant.** After `k` steps:
1. the frontier holds exactly the pairs `(w, σ_s(w))` for vertices at
   distance `k+1`,
2. frontier vertices are pairwise distinct,
3. `seen` holds exactly the vertices at distance ≤ `k+1`. -/
theorem bfs_invariant (s : Fin n) (k : ℕ) :
    (∀ w c, (w, c) ∈ (g.bfsIter s k).frontier ↔
        g.sdist s w = some (k + 1) ∧ c = g.sigma s w)
    ∧ ((g.bfsIter s k).frontier.map Prod.fst).Nodup
    ∧ (∀ w, w ∈ (g.bfsIter s k).seen ↔ ∃ d, d ≤ k + 1 ∧ g.sdist s w = some d) := by
  induction k with
  | zero =>
    refine ⟨fun w c => ?_, by simp [bfsIter, bfsStart], fun w => ?_⟩
    · simp only [bfsIter, Function.iterate_zero_apply, bfsStart,
        List.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨hw, hc⟩
        rw [hw, hc]
        exact ⟨sdist_self s, (sigma_self s).symm⟩
      · rintro ⟨hd, rfl⟩
        have hws := eq_of_sdist_eq_one hd
        refine ⟨hws, ?_⟩
        rw [hws]
        exact sigma_self s
    · simp only [bfsIter, Function.iterate_zero_apply, bfsStart, List.mem_singleton]
      constructor
      · intro hw
        rw [hw]
        exact ⟨1, le_refl 1, sdist_self s⟩
      · rintro ⟨d, hd1, hd⟩
        have h1 := sdist_pos hd
        have hd1' : d = 1 := le_antisymm hd1 h1
        subst hd1'
        exact eq_of_sdist_eq_one hd
  | succ k ih =>
    obtain ⟨ihf, ihnd, ihseen⟩ := ih
    have hstep : g.bfsIter s (k + 1) = g.bfsStep (g.bfsIter s k) :=
      Function.iterate_succ_apply' _ _ _
    -- the membership predicate of the next level ↔ distance k+2
    have hcond : ∀ w : Fin n,
        ((!decide (w ∈ (g.bfsIter s k).seen) &&
          (g.bfsIter s k).frontier.any (fun vc => g.adj vc.1 w)) = true) ↔
          g.sdist s w = some (k + 2) := by
      intro w
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        List.any_eq_true]
      constructor
      · rintro ⟨hns, vc, hvc, hadj⟩
        obtain ⟨hsv, -⟩ := (ihf vc.1 vc.2).mp hvc
        obtain ⟨⟨q, hq, hqlen⟩, -⟩ := sdist_eq_some_iff.mp hsv
        have hwq : w ∉ q := by
          intro hwq
          obtain ⟨q', hq', hq'len⟩ := exists_prefix_path_of_mem hq hwq
          obtain ⟨dw, hdw, hdwle⟩ := sdist_le_of_path hq'
          exact hns ((ihseen w).mpr ⟨dw, by omega, hdw⟩)
        have hcat := path_concat hq hadj hwq
        obtain ⟨dw, hdw, hdwle⟩ := sdist_le_of_path hcat
        rw [show (q ++ [w]).length = k + 2 by simp [hqlen]] at hdwle
        rcases Nat.lt_or_ge dw (k + 2) with hlt | hge
        · exact absurd ((ihseen w).mpr ⟨dw, by omega, hdw⟩) hns
        · rw [le_antisymm hdwle hge] at hdw
          exact hdw
      · intro hsw
        have hsnw : s ≠ w := by
          rintro rfl
          rw [sdist_self s] at hsw
          injection hsw with h
          omega
        refine ⟨?_, ?_⟩
        · intro hws
          obtain ⟨d, hdle, hd⟩ := (ihseen w).mp hws
          rw [hsw] at hd
          injection hd with hd
          omega
        · obtain ⟨⟨p, hp, hplen⟩, -⟩ := sdist_eq_some_iff.mp hsw
          obtain ⟨q, v, rfl, hq, hadj, -⟩ := path_eq_concat hp hsnw
          have hqlen : q.length = k + 1 := by
            simp only [List.length_append, List.length_cons, List.length_nil] at hplen
            omega
          have hsv := sdist_pred_of_shortest hsw hq hqlen hadj
          exact ⟨(v, g.sigma s v), (ihf v _).mpr ⟨hsv, rfl⟩, hadj⟩
    -- the accumulated sum is σ, via the machine-checked recurrence
    have hsum : ∀ w : Fin n, g.sdist s w = some (k + 2) →
        (((g.bfsIter s k).frontier.filter (fun vc => g.adj vc.1 w)).map (·.2)).sum =
          g.sigma s w := by
      intro w hsw
      have hperm : ((g.bfsIter s k).frontier.filter (fun vc => g.adj vc.1 w)).Perm
          ((g.preds s w (k + 1)).map (fun v => (v, g.sigma s v))) := by
        apply List.perm_of_nodup_nodup_toFinset_eq
        · exact (List.Nodup.of_map Prod.fst ihnd).filter _
        · refine ((List.nodup_finRange n).filter _).map fun a b hab => ?_
          simpa using congrArg Prod.fst hab
        · apply Finset.ext
          rintro ⟨v, c⟩
          simp only [List.mem_toFinset, List.mem_filter, List.mem_map]
          constructor
          · rintro ⟨hmem, hadj⟩
            obtain ⟨hsv, rfl⟩ := (ihf v c).mp hmem
            exact ⟨v, mem_preds.mpr ⟨hadj, hsv⟩, rfl⟩
          · rintro ⟨v', hv', heq⟩
            simp only [Prod.mk.injEq] at heq
            obtain ⟨rfl, rfl⟩ := heq
            obtain ⟨hadj, hsv⟩ := mem_preds.mp hv'
            exact ⟨(ihf v' _).mpr ⟨hsv, rfl⟩, hadj⟩
      have hsums := (hperm.map (·.2)).sum_eq
      rw [hsums, List.map_map]
      rw [sigma_eq_sum_preds (by omega) hsw]
      rfl
    refine ⟨fun w c => ?_, ?_, fun w => ?_⟩
    · rw [hstep]
      simp only [bfsStep, List.mem_map, List.mem_filter, List.mem_finRange, true_and]
      constructor
      · rintro ⟨w', hcond', heq⟩
        simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        have hsd := (hcond w').mp hcond'
        exact ⟨hsd, hsum w' hsd⟩
      · rintro ⟨hsd, rfl⟩
        exact ⟨w, (hcond w).mpr hsd, by rw [hsum w hsd]⟩
    · rw [hstep]
      simp only [bfsStep, List.map_map]
      exact ((List.nodup_finRange n).filter _).map fun a b hab => by simpa using hab
    · rw [hstep]
      simp only [bfsStep, List.mem_append, List.map_map, List.mem_map,
        List.mem_filter, List.mem_finRange, true_and]
      constructor
      · rintro (hseen | ⟨w', hcond', heq⟩)
        · obtain ⟨d, hdle, hd⟩ := (ihseen w).mp hseen
          exact ⟨d, by omega, hd⟩
        · have hww : w' = w := by simpa using heq
          exact ⟨k + 2, le_refl _, hww ▸ (hcond w').mp hcond'⟩
      · rintro ⟨d, hdle, hd⟩
        rcases Nat.lt_or_ge d (k + 2) with hlt | hge
        · exact Or.inl ((ihseen w).mpr ⟨d, by omega, hd⟩)
        · have hd2 : d = k + 2 := by omega
          subst hd2
          exact Or.inr ⟨w, (hcond w).mpr hd, by simp⟩

/-! ### The fast interface -/

/-- Fuel-driven scan of successive BFS levels for the target `t`,
returning `(level index, σ)` on the first hit. -/
def searchFrom (g : FinDigraph n) (t : Fin n) : ℕ → ℕ → BFSState n → Option (ℕ × ℕ)
  | 0, _, _ => none
  | fuel + 1, lvl, st =>
    match st.frontier.find? (fun vc => decide (vc.1 = t)) with
    | some vc => some (lvl, vc.2)
    | none => searchFrom g t fuel (lvl + 1) (g.bfsStep st)

/-- BFS query: level index and σ for `t` from source `s`, if reachable. -/
def bfsSearch (g : FinDigraph n) (s t : Fin n) : Option (ℕ × ℕ) :=
  g.searchFrom t n 0 (bfsStart s)

/-- Fast shortest-path length (vertex-count convention, like `sdist`). -/
def sdistFast (g : FinDigraph n) (s t : Fin n) : Option ℕ :=
  (g.bfsSearch s t).map (·.1 + 1)

/-- Fast shortest-path count. -/
def sigmaFast (g : FinDigraph n) (s t : Fin n) : ℕ :=
  ((g.bfsSearch s t).map (·.2)).getD 0

theorem searchFrom_spec (s t : Fin n) (fuel : ℕ) :
    ∀ lvl, g.searchFrom t fuel lvl (g.bfsIter s lvl) =
      (g.sdist s t).bind (fun d =>
        if lvl + 1 ≤ d ∧ d < lvl + 1 + fuel then some (d - 1, g.sigma s t)
        else none) := by
  induction fuel with
  | zero =>
    intro lvl
    cases hd : g.sdist s t with
    | none => rfl
    | some d =>
      show none = if lvl + 1 ≤ d ∧ d < lvl + 1 + 0 then _ else none
      rw [if_neg (by omega)]
  | succ fuel ih =>
    intro lvl
    have hinv := (bfs_invariant (g := g) s lvl).1
    show (match (g.bfsIter s lvl).frontier.find? (fun vc => decide (vc.1 = t)) with
      | some vc => some (lvl, vc.2)
      | none => g.searchFrom t fuel (lvl + 1) (g.bfsStep (g.bfsIter s lvl))) = _
    cases hf : (g.bfsIter s lvl).frontier.find? (fun vc => decide (vc.1 = t)) with
    | some vc =>
      obtain ⟨v, c⟩ := vc
      have hp := List.find?_some hf
      simp only [decide_eq_true_eq] at hp
      subst hp
      obtain ⟨hsd, rfl⟩ := (hinv v c).mp (List.mem_of_find?_eq_some hf)
      rw [hsd]
      show some (lvl, g.sigma s v) =
        if lvl + 1 ≤ lvl + 1 ∧ lvl + 1 < lvl + 1 + (fuel + 1) then
          some (lvl + 1 - 1, g.sigma s v) else none
      rw [if_pos (by omega)]
      simp
    | none =>
      have hnone := List.find?_eq_none.mp hf
      have hne : g.sdist s t ≠ some (lvl + 1) := by
        intro hd
        have := hnone (t, g.sigma s t) ((hinv t _).mpr ⟨hd, rfl⟩)
        simp at this
      rw [show g.bfsStep (g.bfsIter s lvl) = g.bfsIter s (lvl + 1) from
        (Function.iterate_succ_apply' _ _ _).symm, ih (lvl + 1)]
      cases hd : g.sdist s t with
      | none => rfl
      | some d =>
        have hdne : d ≠ lvl + 1 := fun h => hne (h ▸ hd)
        show (if lvl + 1 + 1 ≤ d ∧ d < lvl + 1 + 1 + fuel then
            some (d - 1, g.sigma s t) else none) =
          if lvl + 1 ≤ d ∧ d < lvl + 1 + (fuel + 1) then
            some (d - 1, g.sigma s t) else none
        split <;> split <;> first | rfl | omega

theorem bfsSearch_eq (s t : Fin n) :
    g.bfsSearch s t = (g.sdist s t).map (fun d => (d - 1, g.sigma s t)) := by
  have h := searchFrom_spec (g := g) s t n 0
  rw [bfsIter, Function.iterate_zero_apply] at h
  unfold bfsSearch
  rw [h]
  cases hd : g.sdist s t with
  | none => rfl
  | some d =>
    have h1 := sdist_pos hd
    have h2 := sdist_le_card hd
    show (if 0 + 1 ≤ d ∧ d < 0 + 1 + n then _ else none) = _
    rw [if_pos (by omega)]
    rfl

/-- **The fast distance agrees with the spec on every input.** -/
theorem sdistFast_eq (s t : Fin n) : g.sdistFast s t = g.sdist s t := by
  unfold sdistFast
  rw [bfsSearch_eq]
  cases hd : g.sdist s t with
  | none => rfl
  | some d =>
    have h1 := sdist_pos hd
    simp only [Option.map_some]
    congr 1
    omega

/-- **The fast σ agrees with the spec on every input.** -/
theorem sigmaFast_eq (s t : Fin n) : g.sigmaFast s t = g.sigma s t := by
  unfold sigmaFast
  rw [bfsSearch_eq]
  cases hd : g.sdist s t with
  | none => simp [sigma_eq_zero_of_sdist_none hd]
  | some d => simp

end GTSMDN.FinDigraph
