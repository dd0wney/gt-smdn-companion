"""Betweenness centrality: load pre-computed values, fall back to NetworkX."""
import json
from typing import Optional

try:
    from simulations.loader import GRAPHDB_PATH
except ImportError:  # run as a script from simulations/
    from loader import GRAPHDB_PATH

# Published rankings sit beside the snapshot directory they were computed from.
RESULTS_PATH = GRAPHDB_PATH.parent / "results.json"

# results.json key names differ from snapshot directory names
SNAPSHOT_TO_RESULTS = {
    "steves_utility_no_steve": "steves_utility_without_steve",
    "water_flat": "water_treatment_flat",
    "water_vlan": "water_treatment_vlan",
    "telecom": "telecom_provider",
}

_cache: Optional[dict] = None


def _load() -> dict:
    global _cache
    if _cache is None:
        with RESULTS_PATH.open() as f:
            raw = json.load(f)
        _cache = {}
        for model_name, data in raw.items():
            _cache[model_name] = {r["name"]: r["bc"] for r in data.get("rankings", [])}
    return _cache


def _resolve(model_name: str) -> str:
    return SNAPSHOT_TO_RESULTS.get(model_name, model_name)


def get_bc(model_name: str, node_name: str) -> Optional[float]:
    """Return pre-computed BC for node_name in model_name, or None if absent."""
    return _load().get(_resolve(model_name), {}).get(node_name)


def get_all_bc(model_name: str) -> dict:
    """Return {node_name: bc} for every ranked node in model_name."""
    return dict(_load().get(_resolve(model_name), {}))


def compute_bc_networkx(graph) -> dict:
    """Compute BC via NetworkX for an OTGraph; returns {node_id: bc}."""
    try:
        import networkx as nx
    except ImportError as e:
        raise ImportError("networkx required for fallback BC computation") from e

    return nx.betweenness_centrality(to_networkx(graph), normalized=True)


def to_networkx(graph):
    """Undirected NetworkX graph of an OTGraph, isolated nodes included."""
    import networkx as nx
    G = nx.Graph()
    G.add_nodes_from(n.id for n in graph.nodes)
    G.add_edges_from((e.from_id, e.to_id) for e in graph.edges)
    return G


def get_bc_or_compute(model_name: str, node_name: str, node_id: int, graph) -> float:
    """Return pre-computed BC if available; otherwise compute via NetworkX."""
    val = get_bc(model_name, node_name)
    if val is not None:
        return val
    bc_map = compute_bc_networkx(graph)
    return bc_map.get(node_id, 0.0)


def available_models() -> list:
    return list(_load().keys())


if __name__ == "__main__":
    print("Pre-computed BC models:", available_models())
    for model in available_models():
        bcs = get_all_bc(model)
        if not bcs:
            continue
        top3 = sorted(bcs.items(), key=lambda x: x[1], reverse=True)[:3]
        top_str = ", ".join(f"{n}={v:.4f}" for n, v in top3)
        print(f"  {model}: top3 = {top_str}")
