/-
  GTSMDN.Graph.BrandesFast
  The single-pass accumulation, proven equal to the enumeration spec

  `GTSMDN.Graph.Dependency` proves the recurrence. This module runs it.

  Brandes processes vertices in order of decreasing distance from the
  source. `depDownAux` does that by structural recursion on a level
  count, with an explicit descending level index, so Lean accepts it with
  no `termination_by` and no `decreasing_by`. The alternatives both cost
  more: strong recursion on `n - sdist` forces `Finset.attach`, dependent
  motives and truncated subtraction, and a push-based fold over BFS
  frontiers needs a partial-accumulation invariant.

  `relaxLevel` is deliberately **pull-based**: each vertex reads its own
  successors rather than pushing into its predecessors' slots. Real
  Brandes pushes. Pulling costs the same asymptotically here, because
  `FinDigraph` stores `adj` as a function and any neighbour scan is
  already `O(n)`, and it buys a *pointwise* invariant instead of a
  partial-sum one. That is the difference between a page of proof and a
  chapter of it.

  The fuel inequality in `depDownAux_eq` reads `n + 1 ≤ d + k`, not
  `n + 1 ≤ dv + k`. The second form works in the branch where `v` sits on
  the level being relaxed and fails in the branch where it sits deeper,
  because that branch spends fuel without gaining distance.
-/

import GTSMDN.Graph.Dependency
import GTSMDN.Graph.FastBC

namespace GTSMDN.FinDigraph

variable {n : ℕ} {g : FinDigraph n}

/-! ### A measured negative: explicit memoisation costs more than it saves

The obvious optimisation here is to materialise each level's table into a
`Vector` so later lookups are constant-time indices instead of closure
re-entries. It was tried, in both the naive and the correctly shared
form, and it is **slower**. Timings on a six-vertex directed path,
computing normalized BC at every vertex:

| `tabulate` | time |
|---|---|
| plain closures (what the code does) | **1.5 s** |
| `fun v => (Vector.ofFn f)[v.val]` | 22 s |
| `let tbl := Vector.ofFn f; fun v => tbl[v.val]` | 120 s |

So the vector is pure overhead here, by a factor of roughly eighty. Lean
already shares the argument thunk that `depDownAux` passes into
`relaxLevel`, and `Vector.ofFn` in the interpreter costs more than the
sharing it buys. The lesson is recorded rather than the code, because the
next reader will have the same idea. -/

/-! ### One reverse-BFS relaxation pass -/

/-- Relax the vertices on level `d`. Everything off that level keeps the
value the deeper passes already gave it.

`dist` and `sg` are parameters rather than calls, so the correctness
proof is generic over any table that agrees with the spec. That is what
lets a future single-sweep BFS table drop in without touching a proof. -/
def relaxLevel (g : FinDigraph n) (dist : Fin n → Option ℕ) (sg : Fin n → ℕ)
    (d : ℕ) (tbl : Fin n → ℚ) : Fin n → ℚ :=
  fun v =>
    if dist v = some d then
      ∑ w ∈ Finset.univ.filter (fun w => g.adj v w = true ∧ dist w = some (d + 1)),
        natRatio (sg v) (sg w) * (1 + tbl w)
    else tbl v

/-- Relax `k` levels, deepest first, with the descent starting at level `d`.

Structural in `k`. The recursive call at `d + 1` completes before the
pass at `d` runs, which is exactly Brandes' reverse-BFS order. -/
def depDownAux (g : FinDigraph n) (dist : Fin n → Option ℕ) (sg : Fin n → ℕ)
    : ℕ → ℕ → (Fin n → ℚ)
  | 0,     _ => fun _ => 0
  | k + 1, d => g.relaxLevel dist sg d (g.depDownAux dist sg k (d + 1))

/-- The dependency table for one source, from BFS queries alone.

Fuel `n` from level 1 covers every level, because `sdist_le_card` bounds
a distance by `n` and `sdist_pos` bounds it below by 1.

`dist` and `sg` are passed as plain closures. Wrapping them in a
materialised table is the obvious optimisation and it measures slower --
see the recorded negative above. -/
def depFast (g : FinDigraph n) (s : Fin n) : Fin n → ℚ :=
  g.depDownAux (fun v => g.sdistFast s v) (fun v => g.sigmaFast s v) n 1

/-! ### Correctness -/

/-- An unreachable vertex is never on any level, so it keeps the zero the
base case gave it. -/
theorem depDownAux_eq_zero_of_sdist_none {s : Fin n} {dist : Fin n → Option ℕ}
    {sg : Fin n → ℕ} (hdist : ∀ u, dist u = g.sdist s u)
    {v : Fin n} (hv : g.sdist s v = none) :
    ∀ k d, g.depDownAux dist sg k d v = 0 := by
  intro k
  induction k with
  | zero => intro d; rfl
  | succ k ih =>
    intro d
    have hnone : dist v = none := (hdist v).trans hv
    simp [depDownAux, relaxLevel, hnone, ih (d + 1)]

/-- **The descending-level invariant.**

If the fuel `k` reaches from level `d` up to level `n`, the table is
correct at every vertex sitting on level `d` or deeper. -/
theorem depDownAux_eq {s : Fin n} {dist : Fin n → Option ℕ} {sg : Fin n → ℕ}
    (hdist : ∀ u, dist u = g.sdist s u) (hsg : ∀ u, sg u = g.sigma s u) :
    ∀ (k d : ℕ), n + 1 ≤ d + k → ∀ {v : Fin n} {dv : ℕ},
      g.sdist s v = some dv → d ≤ dv →
      g.depDownAux dist sg k d v = g.dep s v := by
  intro k
  induction k with
  | zero =>
    intro d hk v dv hv hdv
    -- Vacuous: n + 1 ≤ d ≤ dv ≤ n.
    have := sdist_le_card hv
    omega
  | succ k ih =>
    intro d hk v dv hv hdv
    have hdv' : dist v = some dv := (hdist v).trans hv
    show g.relaxLevel dist sg d (g.depDownAux dist sg k (d + 1)) v = _
    unfold relaxLevel
    by_cases hlevel : dist v = some d
    · -- `v` sits on the level being relaxed, so `dv = d`.
      have hvd : dv = d := Option.some.inj (hdv'.symm.trans hlevel)
      subst hvd
      rw [if_pos hlevel, dep_eq_sum_succs hv]
      -- The filter over the table and the successor set coincide.
      have hsets : (Finset.univ.filter
            (fun w => g.adj v w = true ∧ dist w = some (dv + 1)))
          = g.succs s v dv := by
        apply Finset.filter_congr
        intro w _
        rw [hdist w]
      rw [hsets]
      refine Finset.sum_congr rfl fun w hw => ?_
      obtain ⟨-, hsw⟩ := mem_succs.mp hw
      rw [hsg v, hsg w, ih (dv + 1) (by omega) hsw (le_refl _)]
    · -- `v` sits deeper, so the pass leaves it alone.
      rw [if_neg hlevel]
      have : d ≠ dv := fun h => hlevel (h ▸ hdv')
      exact ih (d + 1) (by omega) hv (by omega)

/-- The accumulation reproduces the dependency on every input. -/
theorem depFast_eq (s v : Fin n) : g.depFast s v = g.dep s v := by
  unfold depFast
  have hdist : ∀ u, g.sdistFast s u = g.sdist s u := fun u => sdistFast_eq s u
  have hsg : ∀ u, g.sigmaFast s u = g.sigma s u := fun u => sigmaFast_eq s u
  cases hv : g.sdist s v with
  | none =>
    rw [depDownAux_eq_zero_of_sdist_none hdist hv, dep_eq_zero_of_sdist_none hv]
  | some dv => exact depDownAux_eq hdist hsg n 1 (by omega) hv (sdist_pos hv)

/-! ### The top layer, in the pattern of `FastBC` -/

variable (g)

/-- Raw node betweenness by Brandes' accumulation.

**This is a correctness result, not yet a performance one, and the
difference matters.** Measured against `bcRawFast` on the same graphs,
computing normalized BC at every vertex:

| n | `bcNormBrandes` | `bcNormFast` |
|---|---|---|
| 10 | 2.9 s | 2.9 s |
| 16 | 2.7 s | 2.9 s |

Indistinguishable, because two costs are still paid that Brandes' `O(nm)`
shape does not pay. `depFast s` re-queries `sdistFast`/`sigmaFast` per
lookup rather than taking one BFS sweep per source, and this definition
rebuilds the whole per-source table once for *every* `v` instead of
accumulating all vertices from one pass. Fixing either needs a
single-sweep BFS table and a fold over sources, and neither changes a
theorem here, because `depDownAux_eq` is generic over any `dist` and `sg`
that agree with the spec. -/
def bcRawBrandes (v : Fin n) : ℚ :=
  ∑ s ∈ Finset.univ.erase v, g.depFast s v

/-- Normalized node betweenness by Brandes' accumulation (see `bcNorm`). -/
def bcNormBrandes (v : Fin n) : ℚ :=
  if 2 < n then g.bcRawBrandes v / (((n - 1) * (n - 2) : ℕ) : ℚ)
  else g.bcRawBrandes v

variable {g}

theorem bcRawBrandes_eq (v : Fin n) : g.bcRawBrandes v = g.bcRaw v := by
  unfold bcRawBrandes
  rw [bcRaw_eq_sum_dep]
  exact Finset.sum_congr rfl fun s _ => depFast_eq s v

/-- **Brandes' accumulation agrees with the spec on every input** — so the
proven `[0,1]` bounds transfer to it exactly as they do to `bcNormFast`.

What this buys is a machine-checked account of the *algorithm* Brandes
published and graphdb implements, rather than of an equivalent-but-
different computation. The remaining gap to graphdb is the direction of
the sweep: this pulls, graphdb pushes. -/
theorem bcNormBrandes_eq (v : Fin n) : g.bcNormBrandes v = g.bcNorm v := by
  unfold bcNormBrandes bcNorm
  rw [bcRawBrandes_eq]

/-- The two fast paths agree, which is the cross-check worth having: they
share no code, only the spec they are each proven equal to. -/
theorem bcRawBrandes_eq_bcRawFast (v : Fin n) :
    g.bcRawBrandes v = g.bcRawFast v :=
  (bcRawBrandes_eq v).trans (bcRawFast_eq v).symm

theorem bcNormBrandes_nonneg (v : Fin n) : 0 ≤ g.bcNormBrandes v := by
  rw [bcNormBrandes_eq]; exact g.bcNorm_nonneg v

theorem bcNormBrandes_le_one (v : Fin n) : g.bcNormBrandes v ≤ 1 := by
  rw [bcNormBrandes_eq]; exact g.bcNorm_le_one v

end GTSMDN.FinDigraph
