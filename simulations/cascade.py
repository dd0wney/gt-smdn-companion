"""
Cascade probability Monte Carlo simulation.

Formula (Appendix E):
  P(cascade | v fails) = BC(v) × β^d × [1 - (1-σ)^k]

BC is fixed from graph topology; β, d, σ are sampled over their uncertainty
ranges to produce a distribution of cascade probabilities per node. k is the
logical degree of the node in the graph (number of unique neighbours).
"""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).parent))

import numpy as np
from dataclasses import dataclass
from typing import Optional
from loader import load_snapshot, OTGraph
from bc import get_all_bc, compute_bc_networkx

SEED = 42
N_ITER = 10_000

# Appendix E calibrated parameter uncertainty bounds
# β: per-hop infection rate
BETA_MIN, BETA_MODE, BETA_MAX = 0.10, 0.30, 0.80
# d: network distance to safety-critical node (integer hops)
D_MIN, D_MAX = 1, 3
# σ: stress redistribution factor per dependent node
SIGMA_MIN, SIGMA_MODE, SIGMA_MAX = 0.05, 0.20, 0.70


@dataclass
class CascadeNodeResult:
    name: str
    node_type: str
    level: str
    bc: float
    k: int
    p_mean: float
    p_p50: float
    p_p95: float
    p_above_40pct: float   # fraction of iterations: cascade-probable
    p_below_20pct: float   # fraction of iterations: containable


def _node_degrees(graph: OTGraph, edge_types: Optional[set]) -> dict:
    degree = {}
    for e in graph.edges:
        if edge_types is None or e.edge_type in edge_types:
            degree[e.from_id] = degree.get(e.from_id, 0) + 1
            degree[e.to_id] = degree.get(e.to_id, 0) + 1
    return degree


def _bc_by_name(model_name: str, graph: OTGraph) -> dict:
    precomputed = get_all_bc(model_name)
    if precomputed:
        return precomputed
    # Fallback: compute via NetworkX
    bc_by_id = compute_bc_networkx(graph)
    node_map = {n.id: n for n in graph.nodes}
    return {node_map[nid].name: v for nid, v in bc_by_id.items() if nid in node_map}


def _simulate_node(bc: float, k: int, n: int, rng: np.random.Generator) -> np.ndarray:
    beta = rng.triangular(BETA_MIN, BETA_MODE, BETA_MAX, size=n)
    d = rng.integers(D_MIN, D_MAX + 1, size=n)
    sigma = rng.triangular(SIGMA_MIN, SIGMA_MODE, SIGMA_MAX, size=n)
    return np.clip(bc * (beta ** d) * (1.0 - (1.0 - sigma) ** k), 0.0, 1.0)


def run_cascade_simulation(
    model_name: str,
    edge_types: Optional[set] = None,
    n_iter: int = N_ITER,
    seed: int = SEED,
) -> list:
    """
    Run cascade probability Monte Carlo for every node in model_name.
    Returns list of CascadeNodeResult sorted by p_mean descending.
    edge_types: restrict which edge types define adjacency (None = all).
    """
    graph = load_snapshot(model_name)
    rng = np.random.default_rng(seed)
    bc_map = _bc_by_name(model_name, graph)
    degree = _node_degrees(graph, edge_types)

    results = []
    for node in graph.nodes:
        bc = bc_map.get(node.name, 0.0)
        k = max(degree.get(node.id, 1), 1)
        samples = _simulate_node(bc, k, n_iter, rng)
        results.append(CascadeNodeResult(
            name=node.name,
            node_type=node.node_type,
            level=node.level,
            bc=bc,
            k=k,
            p_mean=float(np.mean(samples)),
            p_p50=float(np.percentile(samples, 50)),
            p_p95=float(np.percentile(samples, 95)),
            p_above_40pct=float(np.mean(samples > 0.4)),
            p_below_20pct=float(np.mean(samples < 0.2)),
        ))

    return sorted(results, key=lambda r: r.p_mean, reverse=True)


def print_report(model_name: str, results: list, top_n: int = 10) -> None:
    print(f"\n{'='*70}")
    print(f"CASCADE PROBABILITY — {model_name.upper()}")
    print(f"{'='*70}")
    print(f"{'Node':<28} {'Type':<10} {'BC':>6} {'k':>4} "
          f"{'P_mean':>8} {'P_p95':>8} {'>40%':>7} {'<20%':>7}")
    print("-" * 70)
    for r in results[:top_n]:
        print(f"{r.name:<28} {r.node_type:<10} {r.bc:>6.3f} {r.k:>4d} "
              f"{r.p_mean:>8.3f} {r.p_p95:>8.3f} "
              f"{r.p_above_40pct:>7.1%} {r.p_below_20pct:>7.1%}")
    cascade_probable = sum(1 for r in results if r.p_above_40pct > 0.5)
    containable = sum(1 for r in results if r.p_below_20pct > 0.5)
    print(f"\n  Cascade-probable nodes (P>40% in majority of iterations): {cascade_probable}")
    print(f"  Containable nodes (P<20% in majority of iterations):       {containable}")


if __name__ == "__main__":
    models = [
        "steves_utility",
        "steves_utility_no_steve",
        "chemical_facility",
        "water_flat",
        "water_vlan",
    ]
    for model in models:
        try:
            results = run_cascade_simulation(model)
            print_report(model, results)
        except Exception as e:
            print(f"\n{model}: ERROR — {e}")

    # Steve before/after comparison
    print(f"\n{'='*70}")
    print("STEVE EFFECT: Cascade probability comparison")
    print(f"{'='*70}")
    before = run_cascade_simulation("steves_utility")
    after = run_cascade_simulation("steves_utility_no_steve")
    steve_before = next((r for r in before if r.name == "Steve"), None)
    scada_before = next((r for r in before if r.name == "SCADA_Server"), None)
    scada_after = next((r for r in after if r.name == "SCADA_Server"), None)

    if steve_before and scada_before and scada_after:
        print(f"\n  Steve (with Steve in graph):     BC={steve_before.bc:.3f}  P_mean={steve_before.p_mean:.3f}")
        print(f"  SCADA_Server (with Steve):       BC={scada_before.bc:.3f}  P_mean={scada_before.p_mean:.3f}")
        print(f"  SCADA_Server (Steve removed):    BC={scada_after.bc:.3f}   P_mean={scada_after.p_mean:.3f}")
        print(f"  SCADA cascade risk increase on Steve removal: "
              f"{scada_after.p_mean/scada_before.p_mean:.1f}×")
