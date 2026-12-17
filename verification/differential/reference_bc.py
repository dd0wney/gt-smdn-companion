"""Definitional betweenness centrality reference (the slow oracle).

Computes node and edge BC directly from the textbook definitions:

    BC(v)      = sum over ordered pairs s != t, v not in {s, t} of
                 sigma_st(v) / sigma_st
    BC(u -> w) = sum over ordered pairs s != t of
                 sigma_s(u) * sigma_w(t) / sigma_st   when the edge lies on
                 a shortest s-t path (d(s,u) + 1 + d(w,t) = d(s,t))

where sigma_st counts shortest s-t paths and sigma_st(v) = sigma_sv * sigma_vt
when d(s,v) + d(v,t) = d(s,t). This is intentionally a *different algorithm*
from Brandes (used by graphdb and NetworkX): the differential tests in
test_bc_differential.py rely on the implementations not sharing failure modes.

Conventions match graphdb's pkg/algorithms/centrality.go: directed unweighted
shortest paths; node normalization 1/((n-1)(n-2)) for n > 2; edge
normalization 1/(n(n-1)) for n > 1. Intended for fixture-sized graphs only.
"""
from __future__ import annotations

from collections import deque
from typing import Dict, Hashable, List, Tuple

Node = Hashable
Edge = Tuple[Node, Node]


def _bfs(adj: Dict[Node, List[Node]], source: Node) -> Tuple[Dict[Node, int], Dict[Node, int]]:
    """Hop distances and shortest-path counts (sigma) from source.
    Unreachable nodes are absent from the returned maps."""
    dist: Dict[Node, int] = {source: 0}
    sigma: Dict[Node, int] = {source: 1}
    queue = deque([source])
    while queue:
        v = queue.popleft()
        for w in adj[v]:
            if w not in dist:
                dist[w] = dist[v] + 1
                queue.append(w)
            if dist[w] == dist[v] + 1:
                sigma[w] = sigma.get(w, 0) + sigma[v]
    return dist, sigma


def _all_pairs(nodes: List[Node], edges: List[Edge]):
    adj: Dict[Node, List[Node]] = {v: [] for v in nodes}
    for u, w in edges:
        if u not in adj or w not in adj:
            raise ValueError(f"edge ({u!r}, {w!r}) references an undeclared node")
        adj[u].append(w)
    dist: Dict[Node, Dict[Node, int]] = {}
    sigma: Dict[Node, Dict[Node, int]] = {}
    for v in nodes:
        dist[v], sigma[v] = _bfs(adj, v)
    return dist, sigma


def node_bc(nodes: List[Node], edges: List[Edge]) -> Dict[Node, float]:
    """Normalized node betweenness centrality by direct pair summation."""
    dist, sigma = _all_pairs(nodes, edges)
    raw = {v: 0.0 for v in nodes}
    for s in nodes:
        for t in nodes:
            if s == t or t not in dist[s]:
                continue
            for v in nodes:
                if v == s or v == t:
                    continue
                if v in dist[s] and t in dist[v] and dist[s][v] + dist[v][t] == dist[s][t]:
                    raw[v] += sigma[s][v] * sigma[v][t] / sigma[s][t]
    n = len(nodes)
    norm = 1.0 / ((n - 1) * (n - 2)) if n > 2 else 1.0
    return {v: bc * norm for v, bc in raw.items()}


def edge_bc(nodes: List[Node], edges: List[Edge]) -> Dict[Edge, float]:
    """Normalized edge betweenness centrality by direct pair summation."""
    dist, sigma = _all_pairs(nodes, edges)
    raw = {e: 0.0 for e in edges}
    for s in nodes:
        for t in nodes:
            if s == t or t not in dist[s]:
                continue
            for u, w in edges:
                if u in dist[s] and t in dist[w] and dist[s][u] + 1 + dist[w][t] == dist[s][t]:
                    raw[(u, w)] += sigma[s][u] * sigma[w][t] / sigma[s][t]
    n = len(nodes)
    norm = 1.0 / (n * (n - 1)) if n > 1 else 1.0
    return {e: bc * norm for e, bc in raw.items()}
