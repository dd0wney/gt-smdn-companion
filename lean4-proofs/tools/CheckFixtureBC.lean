/-
  tools/CheckFixtureBC.lean
  Data-driven runtime check: JSON fixtures vs the Lean BC reference

  Reads the verification/fixtures/*.json files given as arguments, builds
  each graph as a `FinDigraph`, evaluates `bcNorm`/`ebcNorm` with the
  *same library code the kernel-checked theorems are about* — plus the
  verified fast versions `bcNormFast`/`ebcNormFast` (proven equal to the
  spec by `bcNormFast_eq`/`ebcNormFast_eq`, re-exercised here as a
  belt-and-braces runtime differential) — and compares against the JSON
  expectations (tolerance 1e-9, matching the Python and Go differential
  tests). Exits non-zero on any mismatch.

  This binds the JSON contract to the Lean definitions at runtime — the
  kernel-checked theorems in GTSMDN.Graph.Fixtures bind the definitions
  to exact rationals; together a drift on either side fails loudly.

  Run from lean4-proofs/ (oleans must be built):
    lake env lean --run tools/CheckFixtureBC.lean ../verification/fixtures/*.json
-/

import GTSMDN.Graph.Betweenness
import GTSMDN.Graph.FastBC
import Lean.Data.Json

open Lean GTSMDN

/-- Exact rational value of a JSON number (mantissa × 10^-exponent). -/
def qOfJsonNumber (jn : JsonNumber) : ℚ :=
  (jn.mantissa : ℚ) / ((10 : ℚ) ^ jn.exponent)

/-- Same tolerance as the Python and Go differential tests. -/
def tol : ℚ := 1 / 1000000000

structure FixtureData where
  name : String
  nodes : Array String
  edges : Array (String × String)
  nodeBC : List (String × ℚ)
  edgeBC : List (String × ℚ)

def parseExpected (j : Json) : Except String (List (String × ℚ)) := do
  let obj ← j.getObj?
  obj.toList.mapM fun (k, v) => do
    let num ← v.getNum?
    pure (k, qOfJsonNumber num)

def parseFixture (j : Json) : Except String FixtureData := do
  let name ← (← j.getObjVal? "name").getStr?
  let nodes ← (← (← j.getObjVal? "nodes").getArr?).mapM (·.getStr?)
  let edges ← (← (← j.getObjVal? "edges").getArr?).mapM fun e => do
    let arr ← e.getArr?
    match arr[0]?, arr[1]? with
    | some a, some b => pure (← a.getStr?, ← b.getStr?)
    | _, _ => throw s!"{name}: edge entry is not a pair"
  let nodeBC ← parseExpected (← j.getObjVal? "expected_node_bc")
  let edgeBC ← parseExpected (← j.getObjVal? "expected_edge_bc")
  pure { name, nodes, edges, nodeBC, edgeBC }

def checkFixture (path : String) : IO Bool := do
  let txt ← IO.FS.readFile path
  let fx ← IO.ofExcept (Json.parse txt >>= parseFixture)
  let n := fx.nodes.size
  let idxOf : String → Option ℕ := fun s => fx.nodes.findIdx? (· == s)
  let pairs : List (ℕ × ℕ) := fx.edges.toList.filterMap fun (a, b) =>
    match idxOf a, idxOf b with
    | some i, some j => some (i, j)
    | _, _ => none
  let g : FinDigraph n := ⟨fun a b => pairs.contains (a.val, b.val)⟩
  let mut ok := true

  for (nm, expected) in fx.nodeBC do
    match idxOf nm with
    | none =>
      IO.eprintln s!"{fx.name}: expected_node_bc names unknown node {nm}"
      ok := false
    | some i =>
      if h : i < n then
        let actual := g.bcNorm ⟨i, h⟩
        unless |actual - expected| ≤ tol do
          IO.eprintln s!"{fx.name} node {nm}: lean={actual} json≈{expected}"
          ok := false
        let fast := g.bcNormFast ⟨i, h⟩
        unless |fast - expected| ≤ tol do
          IO.eprintln s!"{fx.name} node {nm}: lean-fast={fast} json≈{expected}"
          ok := false
      else
        ok := false

  for (a, b) in fx.edges do
    let key := s!"{a}->{b}"
    match fx.edgeBC.lookup key, idxOf a, idxOf b with
    | some expected, some i, some j =>
      if hi : i < n then
        if hj : j < n then
          let actual := g.ebcNorm (⟨i, hi⟩, ⟨j, hj⟩)
          unless |actual - expected| ≤ tol do
            IO.eprintln s!"{fx.name} edge {key}: lean={actual} json≈{expected}"
            ok := false
          let fast := g.ebcNormFast (⟨i, hi⟩, ⟨j, hj⟩)
          unless |fast - expected| ≤ tol do
            IO.eprintln s!"{fx.name} edge {key}: lean-fast={fast} json≈{expected}"
            ok := false
        else ok := false
      else ok := false
    | _, _, _ =>
      IO.eprintln s!"{fx.name}: edge {key} missing from expected_edge_bc"
      ok := false

  if fx.edgeBC.length != fx.edges.size then
    IO.eprintln
      s!"{fx.name}: expected_edge_bc has {fx.edgeBC.length} entries, graph has {fx.edges.size} edges"
    ok := false

  pure ok

def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    IO.eprintln "usage: lake env lean --run tools/CheckFixtureBC.lean <fixture.json>..."
    return 2
  let mut failures := 0
  for p in args do
    let ok ← checkFixture p
    IO.println s!"{p}: {if ok then "OK" else "MISMATCH"}"
    unless ok do failures := failures + 1
  pure (if failures == 0 then 0 else 1)
