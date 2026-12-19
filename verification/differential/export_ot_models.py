"""Export the book's OT case-study models to the verification JSON shape.

Reads the graphdb snapshots (sibling checkout, read-only — same contract as
the Go differential suite) together with the published BC rankings in
results.json, and writes one JSON per model to verification/models/:

    { "name", "convention", "source", "nodes", "edges", "expected_node_bc" }

`nodes` are the human-readable node names (unique per model, asserted),
`edges` the *directed* edge list exactly as graphdb computed BC over it
(the models are bidirected: each logical link appears in both directions),
and `expected_node_bc` the published values from results.json as a
[name, value] array in ranking order (descending BC) — an array, not an
object, because order matters: checkers that truncate must check the
most load-bearing nodes first, and JSON object order is not preserved by
every parser (Lean's is a sorted TreeMap).

Before writing anything, every model is cross-checked against NetworkX
directed normalized BC; any disagreement with the published values fails
loudly — the export refuses to enshrine numbers it cannot reproduce.

Usage:  .venv/bin/python -m verification.differential.export_ot_models
"""
from __future__ import annotations

import base64
import json
import sys
from pathlib import Path

import networkx as nx

REPO_ROOT = Path(__file__).resolve().parents[2]
# The public companion repo bundles the models; the book repo reads graphdb's.
_BUNDLED = REPO_ROOT / "models"
GRAPHDB_MODELS = (_BUNDLED if _BUNDLED.is_dir() else
                  REPO_ROOT.parent / "graphdb" / "examples" / "ot-representative-models")
OUT_DIR = REPO_ROOT / "verification" / "models"

# data/<snapshot dir> -> results.json key (the published model name)
MODELS = {
    "water_flat": "water_treatment_flat",
    "water_vlan": "water_treatment_vlan",
    "chemical_facility": "chemical_facility",
    "steves_utility_no_steve": "steves_utility_without_steve",
    "steves_utility": "steves_utility",
    "telecom": "telecom_provider",
}

CONVENTION = {
    "directed": True,
    "node_normalization": "1/((n-1)(n-2)) for n>2",
    "note": "bidirected model: every logical link appears as two directed edges",
}

TOLERANCE = 1e-9


def _decode(value: dict) -> str:
    return base64.b64decode(value["Data"]).decode("utf-8")


def load_snapshot(snapshot_dir: Path) -> tuple[dict[int, str], list[tuple[int, int]]]:
    """Return (node id -> name, directed edge list) for one snapshot."""
    snap = json.loads((snapshot_dir / "snapshot.json").read_text())
    names = {d["ID"]: _decode(d["Properties"]["name"]) for d in snap["Nodes"].values()}
    if len(set(names.values())) != len(names):
        raise SystemExit(f"{snapshot_dir.name}: duplicate node names")
    edges = [(d["FromNodeID"], d["ToNodeID"]) for d in snap["Edges"].values()]
    return names, edges


def crosscheck_networkx(names: dict[int, str], edges: list[tuple[int, int]],
                        expected: dict[str, float], model: str) -> None:
    """Refuse to export a model whose published BC NetworkX cannot reproduce."""
    g = nx.DiGraph()
    g.add_nodes_from(names)
    g.add_edges_from(edges)
    bc = nx.betweenness_centrality(g, normalized=True)
    for node_id, name in names.items():
        diff = abs(bc[node_id] - expected[name])
        if diff > TOLERANCE:
            raise SystemExit(
                f"{model}: published bc({name})={expected[name]} but NetworkX "
                f"computes {bc[node_id]} (diff {diff:.2e}) — refusing to export")


def export_model(snapshot_name: str, results_key: str, results: dict,
                 out_dir: Path = OUT_DIR) -> Path:
    names, edges = load_snapshot(GRAPHDB_MODELS / "data" / snapshot_name)
    rankings = results[results_key]["rankings"]
    expected = {entry["name"]: float(entry["bc"]) for entry in rankings}
    if set(expected) != set(names.values()):
        raise SystemExit(f"{results_key}: rankings and snapshot disagree on the node set")

    crosscheck_networkx(names, edges, expected, results_key)

    # Canonical ordering, so that re-exporting an unchanged model reproduces
    # the committed file byte for byte. Sorting by *name* rather than by
    # snapshot ID matters: graphdb may reassign IDs between snapshots, which
    # previously reordered `nodes` without changing the graph. Edge order and
    # node order carry no meaning — betweenness centrality is invariant to
    # both, and CheckModelBC.lean resolves edges by name lookup.
    #
    # `expected_node_bc` is the exception and stays in ranking order, because
    # CheckModelBC.lean truncates with `take k` and relies on the most central
    # nodes appearing first. Name is the tie-break, so that equal scores (the
    # symmetric switches in the water models) do not shuffle between runs.
    out = {
        "name": results_key,
        "convention": CONVENTION,
        "source": f"graphdb examples/ot-representative-models data/{snapshot_name} + results.json",
        "nodes": sorted(names.values()),
        "edges": sorted([names[a], names[b]] for a, b in edges),
        "expected_node_bc": sorted(
            ([entry["name"], float(entry["bc"])] for entry in rankings),
            key=lambda pair: (-pair[1], pair[0]),
        ),
    }
    out_dir.mkdir(parents=True, exist_ok=True)
    path = out_dir / f"{results_key}.json"
    path.write_text(json.dumps(out, indent=2) + "\n")
    return path


def main(argv: list[str] | None = None) -> int:
    import argparse
    ap = argparse.ArgumentParser(description="Export OT case-study models for verification.")
    ap.add_argument("--out", type=Path, default=OUT_DIR,
                    help="output directory (default: verification/models/)")
    args = ap.parse_args(argv)

    results_path = GRAPHDB_MODELS / "results.json"
    if not results_path.exists():
        print(f"graphdb checkout not found at {GRAPHDB_MODELS}", file=sys.stderr)
        return 2
    results = json.loads(results_path.read_text())
    for snapshot_name, results_key in MODELS.items():
        path = export_model(snapshot_name, results_key, results, out_dir=args.out)
        data = json.loads(path.read_text())
        print(f"{results_key:32s} nodes={len(data['nodes']):4d} "
              f"edges={len(data['edges']):4d} -> {path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
