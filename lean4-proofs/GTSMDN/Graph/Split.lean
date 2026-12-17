/-
  GTSMDN.Graph.Split
  The split identity σ_st(v) = σ_sv · σ_vt for v on a shortest path

  The second combinatorial pillar of Brandes-style BC (the first is the
  σ-recurrence of GTSMDN.Graph.Recurrence): a shortest `s → t` path
  through `v` splits at `v` into a shortest `s → v` path and a shortest
  `v → t` path, and the splitting is a bijection. Hence

    σ_st(v) = σ_sv · σ_vt   when sdist s v + sdist v t = sdist s t + 1
    σ_st(v) = 0             otherwise

  (vertex-count convention: the splitting vertex is counted by both legs,
  hence the `+ 1`). This is what lets the verified BFS of
  GTSMDN.Graph.BFS compute pair dependencies — and therefore betweenness
  centrality — from BFS queries alone (GTSMDN.Graph.FastBC), with no path
  enumeration.
-/

import GTSMDN.Graph.Recurrence
import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace GTSMDN.FinDigraph

variable {n : ℕ} {g : FinDigraph n}

/-! ### Walk and path surgery at an interior vertex -/

/-- Joining two walks that share an endpoint vertex (dropping the shared
vertex from the second leg). -/
theorem isWalk_append_tail {p q : List (Fin n)} {v : Fin n}
    (hp : g.isWalk p = true) (hq : g.isWalk q = true)
    (hpl : p.getLast? = some v) (hqh : q.head? = some v) :
    g.isWalk (p ++ q.tail) = true ∧
    (p ++ q.tail).head? = p.head? ∧
    (p ++ q.tail).getLast? = q.getLast? := by
  have hpne : p ≠ [] := isWalk_ne_nil hp
  cases q with
  | nil => exact absurd rfl (isWalk_ne_nil hq)
  | cons b l =>
    simp only [List.head?_cons, Option.some.injEq] at hqh
    subst hqh
    cases l with
    | nil =>
      refine ⟨by simpa using hp, by simp, ?_⟩
      simpa using hpl
    | cons c l' =>
      simp only [List.tail_cons]
      rw [isWalk_iff_isChain] at hq
      have hadj : g.adj b c = true := (List.isChain_cons_cons.mp hq.2).1
      have hch' : List.IsChain (fun a b => g.adj a b = true) (c :: l') :=
        (List.isChain_cons_cons.mp hq.2).2
      refine ⟨?_, ?_, ?_⟩
      · rw [isWalk_iff_isChain] at hp ⊢
        refine ⟨by simp, List.isChain_append.mpr ⟨hp.2, hch', ?_⟩⟩
        intro x hx y hy
        rw [hpl] at hx
        simp only [Option.mem_def, Option.some.injEq] at hx
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        subst hx; subst hy
        exact hadj
      · obtain ⟨a, ha⟩ : ∃ a, p.head? = some a := by
          cases hph : p.head? with
          | none => exact absurd (List.head?_eq_none_iff.mp hph) hpne
          | some a => exact ⟨a, rfl⟩
        rw [List.head?_append, ha]
        rfl
      · rw [List.getLast?_append]
        cases hlast : (c :: l' : List (Fin n)).getLast? with
        | none => simp at hlast
        | some x =>
          rw [List.getLast?_cons_cons, hlast]
          rfl

/-- Splitting a path at any vertex on it: the prefix (up to and including
`v`) is a path `s → v` and the suffix (from `v`) is a path `v → t`. -/
theorem path_split_at_mem {s t v : Fin n} {p : List (Fin n)}
    (hp : g.isPathFromTo s t p = true) (hv : v ∈ p) :
    ∃ l₁ l₂, p = l₁ ++ v :: l₂ ∧
      g.isPathFromTo s v (l₁ ++ [v]) = true ∧
      g.isPathFromTo v t (v :: l₂) = true := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hv
  obtain ⟨hwk, hnd, hh, hl⟩ := isPathFromTo_props hp
  rw [isWalk_iff_isChain] at hwk
  have hch := List.isChain_append.mp hwk.2
  have hpre : (l₁ ++ [v]) <+: (l₁ ++ v :: l₂) := ⟨l₂, by simp⟩
  refine ⟨l₁, l₂, rfl, isPathFromTo_intro ?_ (hnd.sublist hpre.sublist) ?_ ?_,
    isPathFromTo_intro ?_ (hnd.sublist (List.suffix_append l₁ (v :: l₂)).sublist)
      (by simp) ?_⟩
  · rw [isWalk_iff_isChain]
    exact ⟨by simp, hwk.2.prefix hpre⟩
  · rw [List.head?_append] at hh ⊢
    simpa using hh
  · rw [List.getLast?_append]
    rfl
  · rw [isWalk_iff_isChain]
    exact ⟨by simp, hch.2.1⟩
  · rw [List.getLast?_append] at hl
    cases hlast : (v :: l₂ : List (Fin n)).getLast? with
    | none => simp at hlast
    | some x =>
      rw [hlast] at hl
      simpa using hl

/-! ### Shortest-path split and join -/

/-- Splitting a *shortest* path at any vertex on it: minimality forces
both legs to be shortest, with the level equation `dv + dt = d + 1` (the
splitting vertex is counted by both legs). -/
theorem split_shortest {s t v : Fin n} {d : ℕ} {p : List (Fin n)}
    (hst : g.sdist s t = some d) (hp : p ∈ g.shortestPaths s t) (hv : v ∈ p) :
    ∃ dv dt q₁ q₂, g.sdist s v = some dv ∧ g.sdist v t = some dt ∧
      dv + dt = d + 1 ∧ q₁ ∈ g.shortestPaths s v ∧ q₂ ∈ g.shortestPaths v t ∧
      p = q₁ ++ q₂.tail := by
  rw [mem_shortestPaths_iff hst] at hp
  obtain ⟨hpath, hplen⟩ := hp
  obtain ⟨l₁, l₂, rfl, hq₁, hq₂⟩ := path_split_at_mem hpath hv
  obtain ⟨dv, hdv, hdvle⟩ := sdist_le_of_path hq₁
  obtain ⟨dt, hdt, hdtle⟩ := sdist_le_of_path hq₂
  -- triangle: joining a shortest s→v path with a shortest v→t path gives
  -- a walk on dv + dt - 1 vertices, so d ≤ dv + dt - 1; minimality of the
  -- two legs then forces equality throughout.
  obtain ⟨⟨r₁, hr₁, hr₁len⟩, -⟩ := sdist_eq_some_iff.mp hdv
  obtain ⟨⟨r₂, hr₂, hr₂len⟩, -⟩ := sdist_eq_some_iff.mp hdt
  obtain ⟨h₁w, -, h₁h, h₁l⟩ := isPathFromTo_props hr₁
  obtain ⟨h₂w, -, h₂h, h₂l⟩ := isPathFromTo_props hr₂
  obtain ⟨hwk, hwh, hwl⟩ := isWalk_append_tail h₁w h₂w h₁l h₂h
  obtain ⟨d', hd', hd'le⟩ := sdist_le_of_walk hwk (hwh.trans h₁h) (hwl.trans h₂l)
  rw [hst] at hd'
  injection hd' with hd'
  have hr₂pos : r₂ ≠ [] := isWalk_ne_nil h₂w
  have hr₂len' : 1 ≤ r₂.length := List.length_pos_of_ne_nil hr₂pos
  have hjoin : (r₁ ++ r₂.tail).length = r₁.length + r₂.length - 1 := by
    rw [List.length_append, List.length_tail]
    omega
  simp only [List.length_append, List.length_cons] at hplen
  simp only [List.length_append, List.length_cons, List.length_nil] at hdvle
  simp only [List.length_cons] at hdtle
  have hsum : dv + dt = d + 1 ∧ (l₁ ++ [v]).length = dv ∧
      (v :: l₂ : List (Fin n)).length = dt := by
    rw [hjoin, hr₁len, hr₂len] at hd'le
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  exact ⟨dv, dt, l₁ ++ [v], v :: l₂, hdv, hdt, hsum.1,
    (mem_shortestPaths_iff hdv).mpr ⟨hq₁, hsum.2.1⟩,
    (mem_shortestPaths_iff hdt).mpr ⟨hq₂, hsum.2.2⟩,
    by simp⟩

/-- Joining shortest legs through `v` yields a shortest `s → t` path when
the levels add up. The joined walk has minimal vertex count, so it cannot
repeat a vertex: a repeat would splice down to a strictly shorter walk,
contradicting `sdist`. -/
theorem join_mem_shortestPaths {s t v : Fin n} {d dv dt : ℕ}
    (hst : g.sdist s t = some d) (hsv : g.sdist s v = some dv)
    (hvt : g.sdist v t = some dt) (hsum : dv + dt = d + 1)
    {q₁ q₂ : List (Fin n)} (hq₁ : q₁ ∈ g.shortestPaths s v)
    (hq₂ : q₂ ∈ g.shortestPaths v t) :
    q₁ ++ q₂.tail ∈ g.shortestPaths s t ∧ v ∈ q₁ ++ q₂.tail := by
  rw [mem_shortestPaths_iff hsv] at hq₁
  rw [mem_shortestPaths_iff hvt] at hq₂
  obtain ⟨hq₁p, hq₁len⟩ := hq₁
  obtain ⟨hq₂p, hq₂len⟩ := hq₂
  obtain ⟨h₁w, -, h₁h, h₁l⟩ := isPathFromTo_props hq₁p
  obtain ⟨h₂w, -, h₂h, h₂l⟩ := isPathFromTo_props hq₂p
  obtain ⟨hwk, hwh, hwl⟩ := isWalk_append_tail h₁w h₂w h₁l h₂h
  have h₂pos : 1 ≤ q₂.length := List.length_pos_of_ne_nil (isWalk_ne_nil h₂w)
  have hlen : (q₁ ++ q₂.tail).length = d := by
    rw [List.length_append, List.length_tail]
    omega
  have hnd : (q₁ ++ q₂.tail).Nodup := by
    by_contra hnd
    obtain ⟨w, m₁, m₂, m₃, hdec⟩ := exists_dup_decomp hnd
    rw [hdec] at hwk hwh hwl hlen
    obtain ⟨hwk', hh', hl'⟩ := isWalk_splice hwk
    obtain ⟨d', hd', hd'le⟩ :=
      sdist_le_of_walk hwk' (hh'.trans (hwh.trans h₁h)) (hl'.trans (hwl.trans h₂l))
    rw [hst] at hd'
    injection hd' with hd'
    have hshort : (m₁ ++ w :: m₃).length < (m₁ ++ w :: m₂ ++ w :: m₃).length := by
      simp only [List.length_append, List.length_cons]
      omega
    omega
  have hvq₁ : v ∈ q₁ := by
    obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp h₁l
    simp
  exact ⟨(mem_shortestPaths_iff hst).mpr
      ⟨isPathFromTo_intro hwk hnd (hwh.trans h₁h) (hwl.trans h₂l), hlen⟩,
    List.mem_append_left _ hvq₁⟩

/-! ### The split identity -/

private theorem eq_cons_tail_of_head? {l : List (Fin n)} {v : Fin n}
    (h : l.head? = some v) : l = v :: l.tail := by
  cases l with
  | nil => simp at h
  | cons a l => simp_all

/-- Heads of shortest paths: every member starts at the source. -/
private theorem head?_of_mem_shortestPaths {s t : Fin n} {q : List (Fin n)}
    (hq : q ∈ g.shortestPaths s t) : q.head? = some s :=
  (isPathFromTo_props (isPathFromTo_of_mem_shortestPaths hq)).2.2.1

/-- **The split identity** (Brandes' counting lemma, against the
enumeration spec): when `v` lies at the right level between `s` and `t`,
the shortest `s → t` paths through `v` are exactly the joins of a
shortest `s → v` path with a shortest `v → t` path, so their count is
the product σ_sv · σ_vt. -/
theorem sigmaThrough_eq_mul {s t v : Fin n} {d dv dt : ℕ}
    (hst : g.sdist s t = some d) (hsv : g.sdist s v = some dv)
    (hvt : g.sdist v t = some dt) (hsum : dv + dt = d + 1) :
    g.sigmaThrough s t v = g.sigma s v * g.sigma v t := by
  set L := (g.shortestPaths s v).flatMap
    (fun q₁ => (g.shortestPaths v t).map (fun q₂ => q₁ ++ q₂.tail)) with hL
  have hmem : ∀ p, p ∈ L ↔ p ∈ (g.shortestPaths s t).filter (·.contains v) := by
    intro p
    rw [hL, List.mem_flatMap, List.mem_filter]
    constructor
    · rintro ⟨q₁, hq₁, hp⟩
      rw [List.mem_map] at hp
      obtain ⟨q₂, hq₂, rfl⟩ := hp
      obtain ⟨hmem, hv⟩ := join_mem_shortestPaths hst hsv hvt hsum hq₁ hq₂
      exact ⟨hmem, by simpa using hv⟩
    · rintro ⟨hp, hcont⟩
      have hv : v ∈ p := by simpa using hcont
      obtain ⟨dv', dt', q₁, q₂, -, -, -, hq₁, hq₂, rfl⟩ :=
        split_shortest hst hp hv
      exact ⟨q₁, hq₁, List.mem_map.mpr ⟨q₂, hq₂, rfl⟩⟩
  have hLnd : L.Nodup := by
    rw [hL, List.nodup_flatMap]
    constructor
    · intro q₁ _
      refine (shortestPaths_nodup v t).map_on fun q₂ hq₂ q₂' hq₂' heq => ?_
      have ht := List.append_cancel_left heq
      rw [eq_cons_tail_of_head? (head?_of_mem_shortestPaths hq₂),
        eq_cons_tail_of_head? (head?_of_mem_shortestPaths hq₂'), ht]
    · refine (shortestPaths_nodup s v).imp_of_mem fun {q₁ q₁'} hq₁ hq₁' hne => ?_
      intro p hp hp'
      rw [List.mem_map] at hp hp'
      obtain ⟨q₂, hq₂, rfl⟩ := hp
      obtain ⟨q₂', hq₂', heq⟩ := hp'
      have hlen₁ : q₁.length = dv := ((mem_shortestPaths_iff hsv).mp hq₁).2
      have hlen₁' : q₁'.length = dv := ((mem_shortestPaths_iff hsv).mp hq₁').2
      exact hne (List.append_inj heq.symm (hlen₁.trans hlen₁'.symm)).1
  have hperm : ((g.shortestPaths s t).filter (·.contains v)).Perm L :=
    List.perm_of_nodup_nodup_toFinset_eq ((shortestPaths_nodup s t).filter _)
      hLnd (Finset.ext fun p => by
        simp only [List.mem_toFinset]
        exact (hmem p).symm)
  show ((g.shortestPaths s t).filter (·.contains v)).length = _
  rw [hperm.length_eq, hL, List.length_flatMap]
  simp only [List.length_map]
  rw [List.map_const', List.sum_const_nat]
  rfl

/-- No through-paths when `t` is unreachable from `s`. -/
theorem sigmaThrough_eq_zero_of_sdist_none {s t v : Fin n}
    (h : g.sdist s t = none) : g.sigmaThrough s t v = 0 := by
  simp [sigmaThrough, shortestPaths, h]

/-- A nonzero through-count splits: both legs have defined distances and
the levels add up. (Contrapositive of every "v is off the shortest
routes" case at once.) -/
theorem split_levels_of_sigmaThrough_ne_zero {s t v : Fin n} {d : ℕ}
    (hst : g.sdist s t = some d) (hne : g.sigmaThrough s t v ≠ 0) :
    ∃ dv dt, g.sdist s v = some dv ∧ g.sdist v t = some dt ∧
      dv + dt = d + 1 := by
  have hex : ∃ p ∈ g.shortestPaths s t, v ∈ p := by
    by_contra hall
    push Not at hall
    apply hne
    unfold sigmaThrough
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro p hp
    simpa using hall p hp
  obtain ⟨p, hp, hv⟩ := hex
  obtain ⟨dv, dt, -, -, hdv, hdt, hsum, -⟩ := split_shortest hst hp hv
  exact ⟨dv, dt, hdv, hdt, hsum⟩

/-! ### The edge split identity

The same development with the splitting point an *edge* `(a, b)` rather
than a vertex: a shortest path traverses `(a, b)` iff it joins a shortest
`s → a` path to a shortest `b → t` path across the edge, so
σ_st(a,b) = σ_sa · σ_bt when `adj a b` and the levels satisfy
`da + db = d` (no shared vertex this time, hence no `+ 1`). -/

/-- An edge is traversed by a vertex list iff its endpoints occur
consecutively. -/
theorem mem_edgesOf_iff : ∀ {p : List (Fin n)} {a b : Fin n},
    (a, b) ∈ edgesOf p ↔ ∃ l₁ l₂, p = l₁ ++ a :: b :: l₂
  | [], a, b => by
    constructor
    · intro h
      simp [edgesOf] at h
    · rintro ⟨l₁, l₂, h⟩
      have hlen := congrArg List.length h
      simp only [List.length_cons, List.length_nil, List.length_append] at hlen
      omega
  | [x], a, b => by
    constructor
    · intro h
      simp [edgesOf] at h
    · rintro ⟨l₁, l₂, h⟩
      have hlen := congrArg List.length h
      simp only [List.length_cons, List.length_nil, List.length_append] at hlen
      omega
  | x :: y :: r, a, b => by
    rw [show edgesOf (x :: y :: r) = (x, y) :: edgesOf (y :: r) from rfl,
      List.mem_cons, mem_edgesOf_iff (p := y :: r)]
    constructor
    · rintro (heq | ⟨l₁, l₂, hdec⟩)
      · injection heq with h1 h2
        exact ⟨[], r, by simp [h1, h2]⟩
      · exact ⟨x :: l₁, l₂, by simp [hdec]⟩
    · rintro ⟨l₁, l₂, hdec⟩
      cases l₁ with
      | nil =>
        simp only [List.nil_append] at hdec
        injection hdec with h1 h2
        injection h2 with h2a h2b
        left
        rw [h1, h2a]
      | cons z l₁' =>
        simp only [List.cons_append] at hdec
        injection hdec with h1 h2
        right
        exact ⟨l₁', l₂, h2⟩

/-- Joining two walks across an edge between their endpoints. -/
theorem isWalk_append_adj {p q : List (Fin n)} {a b : Fin n}
    (hp : g.isWalk p = true) (hq : g.isWalk q = true)
    (hpl : p.getLast? = some a) (hqh : q.head? = some b)
    (hadj : g.adj a b = true) :
    g.isWalk (p ++ q) = true ∧
    (p ++ q).head? = p.head? ∧
    (p ++ q).getLast? = q.getLast? := by
  have hpne : p ≠ [] := isWalk_ne_nil hp
  have hqne : q ≠ [] := isWalk_ne_nil hq
  refine ⟨?_, ?_, ?_⟩
  · rw [isWalk_iff_isChain] at hp hq ⊢
    refine ⟨by simp [hpne], List.isChain_append.mpr ⟨hp.2, hq.2, ?_⟩⟩
    intro x hx y hy
    rw [hpl] at hx
    rw [hqh] at hy
    simp only [Option.mem_def, Option.some.injEq] at hx hy
    subst hx; subst hy
    exact hadj
  · obtain ⟨c, hc⟩ : ∃ c, p.head? = some c := by
      cases hph : p.head? with
      | none => exact absurd (List.head?_eq_none_iff.mp hph) hpne
      | some c => exact ⟨c, rfl⟩
    rw [List.head?_append, hc]
    rfl
  · rw [List.getLast?_append]
    cases hlast : q.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp hlast) hqne
    | some x => rfl

/-- Splitting a path at a traversed edge: the prefix is a path `s → a`,
the suffix a path `b → t`, and the edge is in the graph. -/
theorem path_split_at_edge {s t a b : Fin n} {p : List (Fin n)}
    (hp : g.isPathFromTo s t p = true) (he : (a, b) ∈ edgesOf p) :
    ∃ l₁ l₂, p = l₁ ++ a :: b :: l₂ ∧ g.adj a b = true ∧
      g.isPathFromTo s a (l₁ ++ [a]) = true ∧
      g.isPathFromTo b t (b :: l₂) = true := by
  obtain ⟨l₁, l₂, rfl⟩ := mem_edgesOf_iff.mp he
  obtain ⟨hwk, hnd, hh, hl⟩ := isPathFromTo_props hp
  rw [isWalk_iff_isChain] at hwk
  have hch := List.isChain_append.mp hwk.2
  have hadj : g.adj a b = true := (List.isChain_cons_cons.mp hch.2.1).1
  have hpre : (l₁ ++ [a]) <+: (l₁ ++ a :: b :: l₂) := ⟨b :: l₂, by simp⟩
  have hsuf : (b :: l₂) <:+ (l₁ ++ a :: b :: l₂) := ⟨l₁ ++ [a], by simp⟩
  refine ⟨l₁, l₂, rfl, hadj,
    isPathFromTo_intro ?_ (hnd.sublist hpre.sublist) ?_ ?_,
    isPathFromTo_intro ?_ (hnd.sublist hsuf.sublist) (by simp) ?_⟩
  · rw [isWalk_iff_isChain]
    exact ⟨by simp, hwk.2.prefix hpre⟩
  · rw [List.head?_append] at hh ⊢
    simpa using hh
  · rw [List.getLast?_append]
    rfl
  · rw [isWalk_iff_isChain]
    exact ⟨by simp, (List.isChain_cons_cons.mp hch.2.1).2⟩
  · rw [List.getLast?_append, List.getLast?_cons_cons] at hl
    cases hlast : (b :: l₂ : List (Fin n)).getLast? with
    | none => simp at hlast
    | some x =>
      rw [hlast] at hl
      simpa using hl

/-- Splitting a *shortest* path at a traversed edge: minimality forces
both legs to be shortest, with the level equation `da + db = d`. -/
theorem split_shortest_edge {s t a b : Fin n} {d : ℕ} {p : List (Fin n)}
    (hst : g.sdist s t = some d) (hp : p ∈ g.shortestPaths s t)
    (he : (a, b) ∈ edgesOf p) :
    ∃ da db q₁ q₂, g.sdist s a = some da ∧ g.sdist b t = some db ∧
      da + db = d ∧ g.adj a b = true ∧ q₁ ∈ g.shortestPaths s a ∧
      q₂ ∈ g.shortestPaths b t ∧ p = q₁ ++ q₂ := by
  rw [mem_shortestPaths_iff hst] at hp
  obtain ⟨hpath, hplen⟩ := hp
  obtain ⟨l₁, l₂, rfl, hadj, hq₁, hq₂⟩ := path_split_at_edge hpath he
  obtain ⟨da, hda, hdale⟩ := sdist_le_of_path hq₁
  obtain ⟨db, hdb, hdble⟩ := sdist_le_of_path hq₂
  obtain ⟨⟨r₁, hr₁, hr₁len⟩, -⟩ := sdist_eq_some_iff.mp hda
  obtain ⟨⟨r₂, hr₂, hr₂len⟩, -⟩ := sdist_eq_some_iff.mp hdb
  obtain ⟨h₁w, -, h₁h, h₁l⟩ := isPathFromTo_props hr₁
  obtain ⟨h₂w, -, h₂h, h₂l⟩ := isPathFromTo_props hr₂
  obtain ⟨hwk, hwh, hwl⟩ := isWalk_append_adj h₁w h₂w h₁l h₂h hadj
  obtain ⟨d', hd', hd'le⟩ := sdist_le_of_walk hwk (hwh.trans h₁h) (hwl.trans h₂l)
  rw [hst] at hd'
  injection hd' with hd'
  rw [List.length_append, hr₁len, hr₂len] at hd'le
  simp only [List.length_append, List.length_cons] at hplen
  simp only [List.length_append, List.length_cons, List.length_nil] at hdale
  simp only [List.length_cons] at hdble
  have hsum : da + db = d ∧ (l₁ ++ [a]).length = da ∧
      (b :: l₂ : List (Fin n)).length = db := by
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  exact ⟨da, db, l₁ ++ [a], b :: l₂, hda, hdb, hsum.1, hadj,
    (mem_shortestPaths_iff hda).mpr ⟨hq₁, hsum.2.1⟩,
    (mem_shortestPaths_iff hdb).mpr ⟨hq₂, hsum.2.2⟩,
    by simp⟩

/-- Joining shortest legs across an edge yields a shortest `s → t` path
traversing that edge, when the levels add up. -/
theorem join_mem_shortestPaths_edge {s t a b : Fin n} {d da db : ℕ}
    (hst : g.sdist s t = some d) (hsa : g.sdist s a = some da)
    (hbt : g.sdist b t = some db) (hsum : da + db = d)
    (hadj : g.adj a b = true) {q₁ q₂ : List (Fin n)}
    (hq₁ : q₁ ∈ g.shortestPaths s a) (hq₂ : q₂ ∈ g.shortestPaths b t) :
    q₁ ++ q₂ ∈ g.shortestPaths s t ∧ (a, b) ∈ edgesOf (q₁ ++ q₂) := by
  rw [mem_shortestPaths_iff hsa] at hq₁
  rw [mem_shortestPaths_iff hbt] at hq₂
  obtain ⟨hq₁p, hq₁len⟩ := hq₁
  obtain ⟨hq₂p, hq₂len⟩ := hq₂
  obtain ⟨h₁w, -, h₁h, h₁l⟩ := isPathFromTo_props hq₁p
  obtain ⟨h₂w, -, h₂h, h₂l⟩ := isPathFromTo_props hq₂p
  obtain ⟨hwk, hwh, hwl⟩ := isWalk_append_adj h₁w h₂w h₁l h₂h hadj
  have hlen : (q₁ ++ q₂).length = d := by
    rw [List.length_append]
    omega
  have hnd : (q₁ ++ q₂).Nodup := by
    by_contra hnd
    obtain ⟨w, m₁, m₂, m₃, hdec⟩ := exists_dup_decomp hnd
    rw [hdec] at hwk hwh hwl hlen
    obtain ⟨hwk', hh', hl'⟩ := isWalk_splice hwk
    obtain ⟨d', hd', hd'le⟩ :=
      sdist_le_of_walk hwk' (hh'.trans (hwh.trans h₁h)) (hl'.trans (hwl.trans h₂l))
    rw [hst] at hd'
    injection hd' with hd'
    have hshort : (m₁ ++ w :: m₃).length < (m₁ ++ w :: m₂ ++ w :: m₃).length := by
      simp only [List.length_append, List.length_cons]
      omega
    omega
  have hedge : (a, b) ∈ edgesOf (q₁ ++ q₂) := by
    obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp h₁l
    rw [eq_cons_tail_of_head? h₂h]
    exact mem_edgesOf_iff.mpr ⟨ys, q₂.tail, by simp⟩
  exact ⟨(mem_shortestPaths_iff hst).mpr
      ⟨isPathFromTo_intro hwk hnd (hwh.trans h₁h) (hwl.trans h₂l), hlen⟩, hedge⟩

/-- **The edge split identity**: when the edge `(a, b)` sits between the
right BFS levels, the shortest `s → t` paths traversing it are exactly
the joins of a shortest `s → a` path with a shortest `b → t` path, so
their count is the product σ_sa · σ_bt. -/
theorem sigmaEdge_eq_mul {s t a b : Fin n} {d da db : ℕ}
    (hst : g.sdist s t = some d) (hsa : g.sdist s a = some da)
    (hbt : g.sdist b t = some db) (hsum : da + db = d)
    (hadj : g.adj a b = true) :
    g.sigmaEdge s t (a, b) = g.sigma s a * g.sigma b t := by
  set L := (g.shortestPaths s a).flatMap
    (fun q₁ => (g.shortestPaths b t).map (fun q₂ => q₁ ++ q₂)) with hL
  have hmem : ∀ p, p ∈ L ↔
      p ∈ (g.shortestPaths s t).filter (fun p => (edgesOf p).contains (a, b)) := by
    intro p
    rw [hL, List.mem_flatMap, List.mem_filter]
    constructor
    · rintro ⟨q₁, hq₁, hp⟩
      rw [List.mem_map] at hp
      obtain ⟨q₂, hq₂, rfl⟩ := hp
      obtain ⟨hmem, he⟩ :=
        join_mem_shortestPaths_edge hst hsa hbt hsum hadj hq₁ hq₂
      exact ⟨hmem, by simpa using he⟩
    · rintro ⟨hp, hcont⟩
      have he : (a, b) ∈ edgesOf p := by simpa using hcont
      obtain ⟨da', db', q₁, q₂, -, -, -, -, hq₁, hq₂, rfl⟩ :=
        split_shortest_edge hst hp he
      exact ⟨q₁, hq₁, List.mem_map.mpr ⟨q₂, hq₂, rfl⟩⟩
  have hLnd : L.Nodup := by
    rw [hL, List.nodup_flatMap]
    constructor
    · intro q₁ _
      exact (shortestPaths_nodup b t).map fun x y h => List.append_cancel_left h
    · refine (shortestPaths_nodup s a).imp_of_mem fun {q₁ q₁'} hq₁ hq₁' hne => ?_
      intro p hp hp'
      rw [List.mem_map] at hp hp'
      obtain ⟨q₂, hq₂, rfl⟩ := hp
      obtain ⟨q₂', hq₂', heq⟩ := hp'
      have hlen₁ : q₁.length = da := ((mem_shortestPaths_iff hsa).mp hq₁).2
      have hlen₁' : q₁'.length = da := ((mem_shortestPaths_iff hsa).mp hq₁').2
      exact hne (List.append_inj heq.symm (hlen₁.trans hlen₁'.symm)).1
  have hperm :
      ((g.shortestPaths s t).filter (fun p => (edgesOf p).contains (a, b))).Perm L :=
    List.perm_of_nodup_nodup_toFinset_eq ((shortestPaths_nodup s t).filter _)
      hLnd (Finset.ext fun p => by
        simp only [List.mem_toFinset]
        exact (hmem p).symm)
  show ((g.shortestPaths s t).filter (fun p => (edgesOf p).contains (a, b))).length = _
  rw [hperm.length_eq, hL, List.length_flatMap]
  simp only [List.length_map]
  rw [List.map_const', List.sum_const_nat]
  rfl

/-- No traversing paths when `t` is unreachable from `s`. -/
theorem sigmaEdge_eq_zero_of_sdist_none {s t : Fin n} {e : Fin n × Fin n}
    (h : g.sdist s t = none) : g.sigmaEdge s t e = 0 := by
  simp [sigmaEdge, shortestPaths, h]

/-- A nonzero edge through-count splits: the edge is in the graph, both
legs have defined distances, and the levels add up. -/
theorem split_levels_of_sigmaEdge_ne_zero {s t a b : Fin n}
    (hne : g.sigmaEdge s t (a, b) ≠ 0) :
    g.adj a b = true ∧ ∃ d da db, g.sdist s t = some d ∧
      g.sdist s a = some da ∧ g.sdist b t = some db ∧ da + db = d := by
  have hex : ∃ p ∈ g.shortestPaths s t, (a, b) ∈ edgesOf p := by
    by_contra hall
    push Not at hall
    apply hne
    unfold sigmaEdge
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro p hp
    simpa using hall p hp
  obtain ⟨p, hp, he⟩ := hex
  obtain ⟨d, hst⟩ : ∃ d, g.sdist s t = some d := by
    cases hst : g.sdist s t with
    | none =>
      simp [shortestPaths, hst] at hp
    | some d => exact ⟨d, rfl⟩
  obtain ⟨da, db, -, -, hda, hdb, hsum, hadj, -⟩ := split_shortest_edge hst hp he
  exact ⟨hadj, d, da, db, hst, hda, hdb, hsum⟩

end GTSMDN.FinDigraph
