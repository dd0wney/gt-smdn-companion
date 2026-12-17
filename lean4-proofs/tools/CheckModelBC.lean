/-
  tools/CheckModelBC.lean
  The book's published BC rankings, recomputed by the verified algorithm

  Reads the verification/models/*.json exports (real OT case-study models
  + the published node BC rankings from graphdb's results.json) and
  recomputes each value with `bcNormFast` — the polynomial-time BC that
  `bcNormFast_eq` proves equal to the enumeration spec on every input.
  A match means the numbers the book prints are reproduced by a formally
  verified algorithm, not just by three implementations that agree.

  Each argument is `<path>` (check every ranked node) or `<path>=<k>`
  (check the top k of the ranking — the rankings are ordered most-central
  first, so a truncated check still covers the nodes the book's argument
  rests on). Exits non-zero on any mismatch.

  Run from lean4-proofs/ (oleans must be built):
    lake env lean --run tools/CheckModelBC.lean \
      ../verification/models/water_treatment_flat.json \
      ../verification/models/telecom_provider.json=2
-/

import GTSMDN.Graph.FastBC
import Lean.Data.Json

open Lean GTSMDN

/-- Exact rational value of a JSON number (mantissa × 10^-exponent). -/
def qOfJsonNumber (jn : JsonNumber) : ℚ :=
  (jn.mantissa : ℚ) / ((10 : ℚ) ^ jn.exponent)

/-- Same tolerance as the rest of the differential suite. -/
def tol : ℚ := 1 / 1000000000

structure ModelData where
  name : String
  nodes : Array String
  edges : Array (String × String)
  /-- Published [name, value] pairs in ranking order (most central first). -/
  nodeBC : List (String × ℚ)

def parseRankings (j : Json) : Except String (List (String × ℚ)) := do
  let arr ← j.getArr?
  arr.toList.mapM fun entry => do
    let pair ← entry.getArr?
    match pair[0]?, pair[1]? with
    | some nm, some v => pure (← nm.getStr?, qOfJsonNumber (← v.getNum?))
    | _, _ => throw "expected_node_bc entry is not a [name, value] pair"

def parseModel (j : Json) : Except String ModelData := do
  let name ← (← j.getObjVal? "name").getStr?
  let nodes ← (← (← j.getObjVal? "nodes").getArr?).mapM (·.getStr?)
  let edges ← (← (← j.getObjVal? "edges").getArr?).mapM fun e => do
    let arr ← e.getArr?
    match arr[0]?, arr[1]? with
    | some a, some b => pure (← a.getStr?, ← b.getStr?)
    | _, _ => throw s!"{name}: edge entry is not a pair"
  let nodeBC ← parseRankings (← j.getObjVal? "expected_node_bc")
  pure { name, nodes, edges, nodeBC }

/-- `<path>` or `<path>=<top-k limit>`. -/
def parseSpec (spec : String) : String × Option ℕ :=
  match spec.splitOn "=" with
  | [p, l] => (p, l.toNat?)
  | _ => (spec, none)

def checkModel (spec : String) : IO Bool := do
  let (path, limit) := parseSpec spec
  let txt ← IO.FS.readFile path
  let md ← IO.ofExcept (Json.parse txt >>= parseModel)
  let n := md.nodes.size
  let idxOf : String → Option ℕ := fun s => md.nodes.findIdx? (· == s)
  let pairs : List (ℕ × ℕ) := md.edges.toList.filterMap fun (a, b) =>
    match idxOf a, idxOf b with
    | some i, some j => some (i, j)
    | _, _ => none
  if pairs.length != md.edges.size then
    IO.eprintln s!"{md.name}: some edges reference unknown nodes"
    return false
  -- O(1) adjacency: BFS queries `adj` in its inner loop, so a List.contains
  -- lookup would multiply every step by |E|.
  let mut rows : Array (Array Bool) := Array.replicate n (Array.replicate n false)
  for (i, j) in pairs do
    rows := rows.modify i (·.set! j true)
  let adjRows := rows
  let g : FinDigraph n :=
    ⟨fun a b => ((adjRows[a.val]?.getD #[])[b.val]?).getD false⟩
  let toCheck := match limit with
    | some k => md.nodeBC.take k
    | none => md.nodeBC
  let mut ok := true
  for (nm, expected) in toCheck do
    match idxOf nm with
    | none =>
      IO.eprintln s!"{md.name}: expected_node_bc names unknown node {nm}"
      ok := false
    | some i =>
      if h : i < n then
        let actual := g.bcNormFast ⟨i, h⟩
        unless |actual - expected| ≤ tol do
          IO.eprintln s!"{md.name} node {nm}: lean-fast={actual} json≈{expected}"
          ok := false
      else
        ok := false
  IO.println s!"{md.name}: {toCheck.length}/{md.nodeBC.length} ranked nodes \
    {if ok then "verified" else "MISMATCH"}"
  pure ok

def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    IO.eprintln "usage: lake env lean --run tools/CheckModelBC.lean <model.json>[=<top-k>]..."
    return 2
  let mut failures := 0
  for spec in args do
    unless (← checkModel spec) do failures := failures + 1
  pure (if failures == 0 then 0 else 1)
