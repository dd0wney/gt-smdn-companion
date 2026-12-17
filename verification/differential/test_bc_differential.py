"""Differential tests for betweenness centrality across implementations.

Three independent computations are held to the same hand-computed fixture
expectations (verification/fixtures/*.json):

1. ``reference_bc`` — a definitional, pair-summation implementation
   (BC(v) = sum over s,t of sigma_st(v)/sigma_st), deliberately a different
   algorithm from Brandes;
2. NetworkX (directed, normalized) — a widely-reviewed third party;
3. graphdb's Brandes (node + edge in one pass) — exercised by the Go test
   in verification/differential/go/, which reads the same fixtures.

The fixtures use graphdb's conventions: directed shortest paths, node
normalization 1/((n-1)(n-2)), edge normalization 1/(n(n-1)). The
``path3_bidirected`` fixture additionally pins the equivalence that
simulations/bc.py's undirected NetworkX fallback relies on.
"""
from __future__ import annotations

import json
import math
import shutil
import subprocess
from pathlib import Path

import pytest

from verification.differential.reference_bc import edge_bc, node_bc

FIXTURE_DIR = Path(__file__).resolve().parents[1] / "fixtures"
FIXTURES = sorted(FIXTURE_DIR.glob("*.json"))
LEAN_ROOT = Path(__file__).resolve().parents[2] / "lean4-proofs"
TOL = 1e-9


def _load(path: Path) -> dict:
    with path.open() as f:
        return json.load(f)


def _assert_close(actual: dict, expected: dict, label: str) -> None:
    assert set(actual) == set(expected), (
        f"{label}: key mismatch — actual {sorted(actual)} vs expected {sorted(expected)}"
    )
    for key, want in expected.items():
        got = actual[key]
        assert math.isclose(got, want, abs_tol=TOL), (
            f"{label}[{key}]: got {got!r}, expected {want!r}"
        )


def test_fixtures_exist():
    assert len(FIXTURES) >= 5, "fixture suite missing — verification/fixtures/*.json"


@pytest.mark.parametrize("fixture_path", FIXTURES, ids=lambda p: p.stem)
def test_reference_node_bc_matches_expected(fixture_path):
    fx = _load(fixture_path)
    actual = node_bc(fx["nodes"], [tuple(e) for e in fx["edges"]])
    _assert_close(actual, fx["expected_node_bc"], f"{fx['name']} node_bc")


@pytest.mark.parametrize("fixture_path", FIXTURES, ids=lambda p: p.stem)
def test_reference_edge_bc_matches_expected(fixture_path):
    fx = _load(fixture_path)
    actual = edge_bc(fx["nodes"], [tuple(e) for e in fx["edges"]])
    actual_by_name = {f"{u}->{v}": bc for (u, v), bc in actual.items()}
    _assert_close(actual_by_name, fx["expected_edge_bc"], f"{fx['name']} edge_bc")


@pytest.mark.parametrize("fixture_path", FIXTURES, ids=lambda p: p.stem)
def test_networkx_node_bc_matches_expected(fixture_path):
    nx = pytest.importorskip("networkx")
    fx = _load(fixture_path)
    G = nx.DiGraph()
    G.add_nodes_from(fx["nodes"])
    G.add_edges_from(tuple(e) for e in fx["edges"])
    actual = nx.betweenness_centrality(G, normalized=True)
    _assert_close(actual, fx["expected_node_bc"], f"{fx['name']} nx node_bc")


@pytest.mark.parametrize("fixture_path", FIXTURES, ids=lambda p: p.stem)
def test_networkx_edge_bc_matches_expected(fixture_path):
    nx = pytest.importorskip("networkx")
    fx = _load(fixture_path)
    G = nx.DiGraph()
    G.add_nodes_from(fx["nodes"])
    G.add_edges_from(tuple(e) for e in fx["edges"])
    actual = {
        f"{u}->{v}": bc
        for (u, v), bc in nx.edge_betweenness_centrality(G, normalized=True).items()
    }
    _assert_close(actual, fx["expected_edge_bc"], f"{fx['name']} nx edge_bc")


def test_lean_reference_matches_fixtures():
    """Lean is the fourth implementation: tools/CheckFixtureBC.lean builds
    each fixture as a FinDigraph and evaluates the same bcNorm/ebcNorm the
    kernel-checked theorems in GTSMDN.Graph.Fixtures are about. Requires
    the GTSMDN oleans (lake build GTSMDN)."""
    if shutil.which("lake") is None:
        pytest.skip("lake not on PATH; Lean differential leg skipped")
    result = subprocess.run(
        ["lake", "env", "lean", "--run", "tools/CheckFixtureBC.lean",
         *[str(p) for p in FIXTURES]],
        cwd=LEAN_ROOT,
        capture_output=True,
        text=True,
        timeout=600,
        check=False,
    )
    assert result.returncode == 0, (
        f"Lean fixture check failed:\n{result.stdout}\n{result.stderr}"
    )


def test_bcpy_undirected_convention_matches_bidirected_fixture():
    """simulations/bc.py falls back to NetworkX on an *undirected* graph while
    graphdb computes *directed* BC. On graphs stored bidirected the two agree:
    directed raw BC doubles, and the directed normalization 1/((n-1)(n-2))
    is half the undirected one. This test pins that equivalence so a future
    convention change in either implementation fails loudly."""
    nx = pytest.importorskip("networkx")
    fx = _load(FIXTURE_DIR / "path3_bidirected.json")
    G = nx.Graph()
    G.add_nodes_from(fx["nodes"])
    G.add_edges_from(tuple(e) for e in fx["edges"])
    undirected = nx.betweenness_centrality(G, normalized=True)
    _assert_close(undirected, fx["expected_node_bc"], "undirected-equivalence")
