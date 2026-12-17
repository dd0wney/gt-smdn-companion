"""
Task 6 — Layer-activation scenario comparison.

Runs cascade and GT-RQ simulations three times per model:
  Layer 1: TECHNICAL edges only         (devices talk to devices)
  Layer 2: TECHNICAL + HUMAN_ACCESS     (+ human actors enter)
  Layer 3: All edges (+ PROCESS)        (+ organisational processes)

Quantifies risk increase from invisible-node layer inclusion,
providing empirical evidence for the book's invisible-node thesis.
"""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).parent))

from dataclasses import dataclass
import numpy as np
import networkx as nx
from loader import load_snapshot
from bc import compute_bc_networkx
from cascade import run_cascade_simulation
from gt_rq import run_gt_rq_simulation, adversarial_multiplier

SEED = 42
N_ITER = 10_000

LAYER_CONFIGS = [
    ("technical_only",   {"TECHNICAL"}),
    ("tech_plus_human",  {"TECHNICAL", "HUMAN_ACCESS"}),
    ("all_layers",       None),          # None = all edge types
]

MODELS = [
    "steves_utility",
    "steves_utility_no_steve",
    "chemical_facility",
]


@dataclass
class LayerResult:
    model_name: str
    layer_name: str
    edge_types: object  # set or None
    # Top-node cascade stats
    top_node_name: str
    top_node_bc: float
    top_node_p_mean: float
    # Network-level
    nodes_above_30pct_threshold: int
    # GT-RQ
    gt_rq_mean_random: float
    gt_rq_adversarial_mult: float


def _compute_bc_for_layer(model_name: str, graph, edge_types) -> dict:
    """Compute BC restricted to the given edge type set."""
    G = nx.Graph()
    G.add_nodes_from(n.id for n in graph.nodes)
    for e in graph.edges:
        if edge_types is None or e.edge_type in edge_types:
            G.add_edge(e.from_id, e.to_id)
    if G.number_of_edges() == 0:
        return {}
    bc_by_id = nx.betweenness_centrality(G, normalized=True)
    node_map = {n.id: n for n in graph.nodes}
    return {node_map[nid].name: v for nid, v in bc_by_id.items() if nid in node_map}


def run_layer_scenarios(
    models: list = MODELS,
    n_iter: int = N_ITER,
    seed: int = SEED,
) -> list:
    results = []
    for model_name in models:
        graph = load_snapshot(model_name)
        for layer_name, edge_types in LAYER_CONFIGS:
            # Cascade: use NetworkX BC computed for this specific layer
            # (pre-computed BC in results.json uses all layers)
            bc_map = _compute_bc_for_layer(model_name, graph, edge_types)
            if not bc_map or all(v == 0 for v in bc_map.values()):
                continue

            # Run cascade via a minimal inline version using layer BC
            from cascade import (BETA_MIN, BETA_MODE, BETA_MAX,
                                 D_MIN, D_MAX, SIGMA_MIN, SIGMA_MODE,
                                 SIGMA_MAX, _node_degrees, _simulate_node,
                                 CascadeNodeResult)
            rng = np.random.default_rng(seed)
            degree = _node_degrees(graph, edge_types)
            cascade_results = []
            for node in graph.nodes:
                bc = bc_map.get(node.name, 0.0)
                k = max(degree.get(node.id, 1), 1)
                samples = _simulate_node(bc, k, n_iter, rng)
                cascade_results.append(CascadeNodeResult(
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
            cascade_results.sort(key=lambda r: r.p_mean, reverse=True)
            top = cascade_results[0]

            above_30 = sum(1 for r in cascade_results if r.p_mean > 0.30)

            # GT-RQ for this layer (uses layer-specific BC list)
            bc_values = list(bc_map.values())
            from gt_rq import adversarial_multiplier as adv_mult
            rand_r = _run_gt_rq_for_layer(model_name, graph, bc_values, False, n_iter, seed)
            adv_r = _run_gt_rq_for_layer(model_name, graph, bc_values, True, n_iter, seed)
            mult = adv_mult(rand_r, adv_r)

            results.append(LayerResult(
                model_name=model_name,
                layer_name=layer_name,
                edge_types=edge_types,
                top_node_name=top.name,
                top_node_bc=top.bc,
                top_node_p_mean=top.p_mean,
                nodes_above_30pct_threshold=above_30,
                gt_rq_mean_random=rand_r.gt_rq_mean,
                gt_rq_adversarial_mult=mult,
            ))

    return results


def _run_gt_rq_for_layer(model_name, graph, bc_values, adversarial, n_iter, seed):
    """GT-RQ for a layer's pre-computed bc_values (not results.json).

    Delegates to the canonical kernel so the formula cannot drift.
    """
    from gt_rq import simulate_gt_rq
    return simulate_gt_rq(bc_values, adversarial=adversarial, n_iter=n_iter,
                          seed=seed, model_name=model_name)


def print_scenario_report(results: list) -> None:
    current_model = None
    for r in results:
        if r.model_name != current_model:
            current_model = r.model_name
            print(f"\n{'='*72}")
            print(f"LAYER SCENARIOS — {r.model_name.upper()}")
            print(f"{'='*72}")
            print(f"  {'Layer':<20} {'Top node':<28} {'BC':>6} {'P_mean':>8} "
                  f"{'GT-RQ':>8} {'Adv×':>6}")
            print(f"  {'-'*70}")
        print(f"  {r.layer_name:<20} {r.top_node_name:<28} {r.top_node_bc:>6.3f} "
              f"{r.top_node_p_mean:>8.3f} {r.gt_rq_mean_random:>8.3f} "
              f"{r.gt_rq_adversarial_mult:>6.2f}×")


def compute_layer_deltas(results: list) -> dict:
    """
    For each model, compute risk delta from technical_only → all_layers.
    Returns {model_name: {"cascade_delta": float, "gt_rq_delta": float}}.
    """
    by_model = {}
    for r in results:
        by_model.setdefault(r.model_name, {})[r.layer_name] = r

    deltas = {}
    for model, layers in by_model.items():
        if "technical_only" not in layers or "all_layers" not in layers:
            continue
        t = layers["technical_only"]
        a = layers["all_layers"]
        deltas[model] = {
            "cascade_delta": (a.top_node_p_mean - t.top_node_p_mean) / max(t.top_node_p_mean, 1e-9),
            "gt_rq_delta": (t.gt_rq_mean_random - a.gt_rq_mean_random) / max(t.gt_rq_mean_random, 1e-9),
            "cascade_technical": t.top_node_p_mean,
            "cascade_all_layers": a.top_node_p_mean,
        }
    return deltas


if __name__ == "__main__":
    print("Running layer-activation scenario comparison...")
    results = run_layer_scenarios()
    print_scenario_report(results)

    print(f"\n{'='*72}")
    print("INVISIBLE-NODE RISK DELTA (technical → all layers)")
    print(f"{'='*72}")
    deltas = compute_layer_deltas(results)
    for model, d in deltas.items():
        pct = d["cascade_delta"] * 100
        print(f"  {model:<40}  cascade +{pct:>5.0f}%  "
              f"(P: {d['cascade_technical']:.3f} → {d['cascade_all_layers']:.3f})")
