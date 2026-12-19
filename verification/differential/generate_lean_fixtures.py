"""Generate lean4-proofs/GTSMDN/Graph/Fixtures.lean from the JSON fixtures.

For every fixture in verification/fixtures/, this emits:
  * the graph as a `FinDigraph n` literal,
  * `decide`-provable sigma/sigmaThrough/sigmaEdge value lemmas for every
    reachable ordered pair the BC sums touch, and
  * a kernel-checked theorem per node (`bcNorm`) and per edge (`ebcNorm`)
    asserting the exact rational the JSON expects.

The expected rationals are recomputed here by brute-force simple-path
enumeration (mirroring GTSMDN.Graph.PathCount semantics) and asserted
against the JSON floats before anything is written — generation fails
loudly on any disagreement, so the emitted Lean theorems and the JSON
contract cannot drift silently.

Maintenance: rerun after editing fixtures —
    .venv/bin/python verification/differential/generate_lean_fixtures.py
then rebuild with `lake build GTSMDN.Graph.Fixtures`.
"""
from __future__ import annotations

import json
import math
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Tuple

REPO_ROOT = Path(__file__).resolve().parents[2]
FIXTURE_DIR = REPO_ROOT / "verification" / "fixtures"
OUT_PATH = REPO_ROOT / "lean4-proofs" / "GTSMDN" / "Graph" / "Fixtures.lean"
TOL = 1e-9

SUM_UNIV = {3: "Fin.sum_univ_three", 4: "Fin.sum_univ_four", 5: "Fin.sum_univ_five"}


def lower_camel(name: str) -> str:
    parts = name.split("_")
    return parts[0] + "".join(p.capitalize() for p in parts[1:])


def simple_paths(n: int, adj: set, s: int, t: int) -> List[List[int]]:
    """All vertex-distinct walks s -> t (mirrors isPathFromTo)."""
    out: List[List[int]] = []

    def dfs(path: List[int]) -> None:
        if path[-1] == t:
            out.append(path.copy())
            # [t] itself is a valid path when s == t; longer extensions may
            # not revisit t, so stop here exactly like Nodup filtering does.
            return
        for w in range(n):
            if (path[-1], w) in adj and w not in path:
                path.append(w)
                dfs(path)
                path.pop()

    dfs([s])
    return out


def shortest_paths(n: int, adj: set, s: int, t: int) -> List[List[int]]:
    paths = simple_paths(n, adj, s, t)
    if not paths:
        return []
    d = min(len(p) for p in paths)
    return [p for p in paths if len(p) == d]


def frac_str(q: Fraction) -> str:
    return str(q.numerator) if q.denominator == 1 else f"{q.numerator}/{q.denominator}"


def generate_fixture(fx: dict) -> str:
    name = lower_camel(fx["name"])
    nodes: List[str] = fx["nodes"]
    n = len(nodes)
    idx = {v: i for i, v in enumerate(nodes)}
    edges = [(idx[a], idx[b]) for a, b in fx["edges"]]
    adj = set(edges)
    if n not in SUM_UNIV:
        raise ValueError(f"{fx['name']}: no Fin.sum_univ_* lemma for n={n}")

    sp: Dict[Tuple[int, int], List[List[int]]] = {
        (s, t): shortest_paths(n, adj, s, t)
        for s in range(n) for t in range(n) if s != t
    }
    sigma = {k: len(v) for k, v in sp.items()}
    all_pairs = sorted(sigma)
    reachable = [k for k in all_pairs if sigma[k] > 0]

    lines: List[str] = []
    lines.append(f"/-! ### {fx['name']} -/")
    lines.append("")
    pairs = ", ".join(f"({a}, {b})" for a, b in edges)
    lines.append(f"/-- {fx['name']}: vertices {nodes} as `Fin {n}` in order. -/")
    lines.append(f"def {name} : FinDigraph {n} where")
    lines.append(f"  adj := fun a b => [{pairs}].contains (a.val, b.val)")
    lines.append("")

    # Shared sigma value lemmas for ALL ordered pairs: unreachable pairs
    # rewrite to 0 so `simp +decide` never has to evaluate the expensive
    # enumeration inside a guard (the n=5 heartbeat killer).
    for s, t in all_pairs:
        lines.append(
            f"private theorem {name}_sg_{s}_{t} : "
            f"{name}.sigma {s} {t} = {sigma[(s, t)]} := by decide"
        )
    lines.append("")

    sum_univ = SUM_UNIV[n]

    # Node theorems.
    for v_name, expected in fx["expected_node_bc"].items():
        v = idx[v_name]
        guarded = [(s, t) for (s, t) in all_pairs if s != v and t != v]
        used = [(s, t) for (s, t) in guarded if sigma[(s, t)] > 0]
        bc_raw = Fraction(0)
        through_lemmas: List[str] = []
        for s, t in used:
            st = sum(1 for p in sp[(s, t)] if v in p)
            bc_raw += Fraction(st, sigma[(s, t)])
            through_lemmas.append(f"{name}_th_{s}_{t}_{v}")
            lines.append(
                f"private theorem {name}_th_{s}_{t}_{v} : "
                f"{name}.sigmaThrough {s} {t} {v} = {st} := by decide"
            )
        bc = bc_raw / ((n - 1) * (n - 2)) if n > 2 else bc_raw
        if not math.isclose(float(bc), expected, abs_tol=TOL):
            raise AssertionError(
                f"{fx['name']} node {v_name}: computed {bc}, JSON expects {expected}"
            )
        sigma_lemmas = [f"{name}_sg_{s}_{t}" for s, t in guarded]
        lemmas = ",\n    ".join(
            ["FinDigraph.bcNorm", "FinDigraph.bcRaw_eq_sum_univ", sum_univ,
             "FinDigraph.pairDep", "natRatio"] + sigma_lemmas + through_lemmas
        )
        lines.append("")
        lines.append(f"/-- Kernel-checked: BC({v_name}) in {fx['name']} "
                     f"is exactly {frac_str(bc)} (JSON: {expected}). -/")
        lines.append(f"theorem {name}_bc_{v} : {name}.bcNorm {v} = {frac_str(bc)} := by")
        lines.append(f"  simp +decide only [{lemmas}]")
        lines.append("  norm_num")
        lines.append("")

    # Edge theorems.
    for (a_name, b_name) in fx["edges"]:
        a, b = idx[a_name], idx[b_name]
        key = f"{a_name}->{b_name}"
        expected = fx["expected_edge_bc"][key]
        ebc_raw = Fraction(0)
        edge_lemmas: List[str] = []
        for s, t in reachable:
            se = sum(1 for p in sp[(s, t)] if (a, b) in zip(p, p[1:], strict=False))
            ebc_raw += Fraction(se, sigma[(s, t)])
            edge_lemmas.append(f"{name}_se_{s}_{t}_{a}_{b}")
            lines.append(
                f"private theorem {name}_se_{s}_{t}_{a}_{b} : "
                f"{name}.sigmaEdge {s} {t} ({a}, {b}) = {se} := by decide"
            )
        ebc = ebc_raw / (n * (n - 1)) if n > 1 else ebc_raw
        if not math.isclose(float(ebc), expected, abs_tol=TOL):
            raise AssertionError(
                f"{fx['name']} edge {key}: computed {ebc}, JSON expects {expected}"
            )
        sigma_lemmas = [f"{name}_sg_{s}_{t}" for s, t in all_pairs]
        lemmas = ",\n    ".join(
            ["FinDigraph.ebcNorm", "FinDigraph.ebcRaw_eq_sum_univ", sum_univ,
             "FinDigraph.edgeDep", "natRatio"] + sigma_lemmas + edge_lemmas
        )
        lines.append("")
        lines.append(f"/-- Kernel-checked: edge BC({key}) in {fx['name']} "
                     f"is exactly {frac_str(ebc)} (JSON: {expected}). -/")
        lines.append(
            f"theorem {name}_ebc_{a}_{b} : {name}.ebcNorm ({a}, {b}) = {frac_str(ebc)} := by")
        lines.append(f"  simp +decide only [{lemmas}]")
        lines.append("  norm_num")
        lines.append("")

    return "\n".join(lines)


HEADER = '''/-
  GTSMDN.Graph.Fixtures
  Kernel-checked betweenness centralities for the differential fixtures

  GENERATED by verification/differential/generate_lean_fixtures.py — do
  not edit by hand; rerun the generator after changing the JSON fixtures.

  Every node and edge BC value in verification/fixtures/*.json is proved
  here as an exact rational identity, making Lean the fourth — and only
  machine-checked — implementation in the differential suite alongside
  the definitional Python reference, NetworkX, and graphdb's Brandes.

  Proof pattern (kernel-ℚ arithmetic does not reduce, so `decide` cannot
  evaluate `bcNorm` directly): the sigma counts are pure ℕ/List
  computations proved by `decide`; `bcRaw_eq_sum_univ`/`Fin.sum_univ_*`
  expand the BC sum into guarded terms; `simp +decide` resolves the
  guards and substitutes the counts; `norm_num` finishes the exact
  rational arithmetic.
-/

import GTSMDN.Graph.Betweenness

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

namespace GTSMDN.Fixtures

open GTSMDN

'''

FOOTER = '''end GTSMDN.Fixtures
'''


def main() -> None:
    sections = []
    for path in sorted(FIXTURE_DIR.glob("*.json")):
        with path.open() as f:
            sections.append(generate_fixture(json.load(f)))
    OUT_PATH.write_text(HEADER + "\n".join(sections) + FOOTER)
    print(f"wrote {OUT_PATH}")


if __name__ == "__main__":
    main()
