"""The book's published BC rankings, verified three ways.

The committed verification/models/*.json files carry the real OT
case-study graphs together with the published node BC rankings
(graphdb's results.json — the numbers behind the book's case studies).
This suite holds them to:

1. NetworkX recomputation from the committed files alone (every node of
   every model, telecom's 114 included) — no sibling checkout needed.
2. Export sync: regenerating from the graphdb checkout reproduces the
   committed files byte-for-byte (skipped when graphdb is absent).
3. The Lean leg: `bcNormFast` — proven equal to the enumeration spec by
   `bcNormFast_eq` — recomputes the rankings. Small and medium models in
   full; telecom's top 2 only (the interpreter needs ~1 min per
   114-node vertex; `make verify-models-full` covers the rest by hand).

Run via `make verify-models`.
"""
from __future__ import annotations

import json
import shutil
import subprocess
from pathlib import Path

import networkx as nx
import pytest

from verification.differential.export_ot_models import GRAPHDB_MODELS

REPO_ROOT = Path(__file__).resolve().parents[2]
MODELS_DIR = REPO_ROOT / "verification" / "models"
LEAN_ROOT = REPO_ROOT / "lean4-proofs"

TOLERANCE = 1e-9

MODEL_FILES = sorted(MODELS_DIR.glob("*.json"))
MODEL_IDS = [p.stem for p in MODEL_FILES]

# Lean interpreter budget: full rankings where a vertex costs seconds,
# top-of-ranking spot checks where it costs a minute.
LEAN_SPECS = [
    "water_treatment_flat.json",
    "water_treatment_vlan.json",
    "chemical_facility.json",
    "steves_utility.json",
    "steves_utility_without_steve.json",
    "telecom_provider.json=2",
]


def test_models_are_exported():
    assert len(MODEL_FILES) == 6, "expected six exported case-study models"


@pytest.mark.parametrize("model_file", MODEL_FILES, ids=MODEL_IDS)
def test_published_bc_matches_networkx(model_file: Path):
    """Every published value, recomputed from the committed graph alone."""
    data = json.loads(model_file.read_text())
    g = nx.DiGraph()
    g.add_nodes_from(data["nodes"])
    g.add_edges_from(map(tuple, data["edges"]))
    bc = nx.betweenness_centrality(g, normalized=True)
    expected = dict(map(tuple, data["expected_node_bc"]))
    assert set(expected) == set(data["nodes"])
    for name, value in expected.items():
        assert abs(bc[name] - value) <= TOLERANCE, (
            f"{data['name']}: published bc({name})={value}, NetworkX={bc[name]}")


@pytest.mark.skipif(not (GRAPHDB_MODELS / "results.json").exists(),
                    reason="sibling graphdb checkout not available")
def test_committed_models_in_sync_with_graphdb_export(tmp_path: Path):
    """Regenerating from graphdb reproduces the committed files exactly."""
    from verification.differential.export_ot_models import main as export_main
    assert export_main(["--out", str(tmp_path)]) == 0
    fresh = sorted(tmp_path.glob("*.json"))
    assert [p.name for p in fresh] == [p.name for p in MODEL_FILES]
    for new, committed in zip(fresh, MODEL_FILES, strict=True):
        assert new.read_text() == committed.read_text(), (
            f"{committed.name} is stale — rerun "
            "`.venv/bin/python -m verification.differential.export_ot_models`")


@pytest.mark.skipif(shutil.which("lake") is None, reason="lake not on PATH")
def test_lean_fast_bc_reproduces_published_rankings():
    """The formally verified algorithm recomputes the published numbers."""
    args = [str(MODELS_DIR / spec) for spec in LEAN_SPECS]
    proc = subprocess.run(
        ["lake", "env", "lean", "--run", "tools/CheckModelBC.lean", *args],
        cwd=LEAN_ROOT, capture_output=True, text=True, timeout=1200,
    )
    assert proc.returncode == 0, (
        f"CheckModelBC failed\nstdout:\n{proc.stdout}\nstderr:\n{proc.stderr}")
    assert proc.stdout.count("verified") == len(LEAN_SPECS)
