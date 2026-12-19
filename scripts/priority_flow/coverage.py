"""Measure what Priority Flow actually eliminates, on a named facility model.

The certifier in ``certify.py`` answers the *qualitative* question: given a
downhill-only flow list, the Lean kernel proves no upstream path exists. This
module answers the *quantitative* one: on a real topology, what share of
attack paths does Priority Flow remove, that is, what share of adversary
reachability does a unidirectional boundary remove?

Model
-----
An attack path is a directed path from an *entry* node (somewhere an external
adversary can plausibly land first) to a *critical* node (something whose
compromise causes physical harm). The measured quantity is the share of
(entry, critical) pairs that become unreachable once the boundary is enforced.

Pair reachability is used rather than a count of simple paths, because the
number of simple paths explodes with topology size and rewards dense graphs
for being dense. Pairs are stable, interpretable, and match how an operator
reasons: can this starting point still reach that turbine, yes or no?

The load-bearing modelling decision
-----------------------------------
A data diode is hardware. It cuts a *network* edge. It does not cut a person.

So enforcement removes an edge only when both endpoints are technical assets
and the edge runs uphill in priority. Edges incident to a human or process
node survive, because Steve carries a laptop between rooms, approves his own
change requests, and knows every password regardless of what is installed at
the boundary.

That single rule is why the share removed varies by model (all of the paths
in one published model, half in another, none in a third), and why the
residue is shaped like the invisible nodes of Chapter 1.
"""
from __future__ import annotations

import json
from dataclasses import dataclass, field
from pathlib import Path
from typing import Iterable

import networkx as nx

REPO_ROOT = Path(__file__).resolve().parents[2]
MODELS_DIR = REPO_ROOT / "verification" / "models"
ZONES_PATH = Path(__file__).resolve().parent / "zones.json"


@dataclass(frozen=True)
class ZoneSpec:
    """Zone assignment for one facility model.

    ``priority`` follows the book's convention: higher means more critical, so
    a permitted flow runs from high priority to low. ``actors`` are the human
    and process nodes a physical boundary control cannot sever.
    """

    name: str
    priority: dict[str, int]
    actors: frozenset[str]
    entries: frozenset[str]
    criticals: frozenset[str]

    def is_actor(self, node: str) -> bool:
        return node in self.actors


@dataclass
class CoverageResult:
    model: str
    pairs_total: int
    reachable_before: int
    reachable_after: int
    edges_removed: int
    edges_kept_via_actors: int
    surviving: list[tuple[str, str]] = field(default_factory=list)
    survivor_actors: dict[str, int] = field(default_factory=dict)

    @property
    def eliminated(self) -> int:
        return self.reachable_before - self.reachable_after

    @property
    def share_eliminated(self) -> float:
        if not self.reachable_before:
            return 0.0
        return self.eliminated / self.reachable_before


def load_zones(path: Path = ZONES_PATH) -> dict[str, ZoneSpec]:
    raw = json.loads(Path(path).read_text())
    out: dict[str, ZoneSpec] = {}
    for name, spec in raw.items():
        if name.startswith("_"):  # documentation keys
            continue
        out[name] = ZoneSpec(
            name=name,
            priority={k: int(v) for k, v in spec["priority"].items()},
            actors=frozenset(spec["actors"]),
            entries=frozenset(spec["entries"]),
            criticals=frozenset(spec["criticals"]),
        )
    return out


def load_graph(model: str, models_dir: Path = MODELS_DIR) -> nx.DiGraph:
    m = json.loads((Path(models_dir) / f"{model}.json").read_text())
    g = nx.DiGraph()
    g.add_nodes_from(m["nodes"])
    g.add_edges_from(map(tuple, m["edges"]))
    return g


def enforce_priority_flow(g: nx.DiGraph, zones: ZoneSpec) -> tuple[nx.DiGraph, int, int]:
    """Return (enforced graph, edges removed, uphill edges kept via actors).

    An edge is removed when both endpoints are technical assets with a known
    priority and the edge runs uphill. Everything else stays, including every
    edge touching a human or process node.
    """
    h = g.copy()
    removed = 0
    kept_via_actors = 0
    for src, dst in list(g.edges()):
        p_src = zones.priority.get(src)
        p_dst = zones.priority.get(dst)
        uphill = p_src is not None and p_dst is not None and p_dst > p_src
        if not uphill:
            continue
        if zones.is_actor(src) or zones.is_actor(dst):
            kept_via_actors += 1
            continue
        h.remove_edge(src, dst)
        removed += 1
    return h, removed, kept_via_actors


def _reachable_pairs(g: nx.DiGraph, entries: Iterable[str],
                     criticals: Iterable[str]) -> set[tuple[str, str]]:
    out: set[tuple[str, str]] = set()
    crit = set(criticals)
    for e in entries:
        if e not in g:
            continue
        seen = nx.descendants(g, e)
        for c in crit & seen:
            out.add((e, c))
    return out


def _actors_on_path(g: nx.DiGraph, src: str, dst: str, zones: ZoneSpec) -> list[str]:
    try:
        path = nx.shortest_path(g, src, dst)
    except (nx.NetworkXNoPath, nx.NodeNotFound):
        return []
    return [n for n in path if zones.is_actor(n)]


def measure(model: str, zones: ZoneSpec, models_dir: Path = MODELS_DIR) -> CoverageResult:
    g = load_graph(model, models_dir)
    before = _reachable_pairs(g, zones.entries, zones.criticals)
    h, removed, kept = enforce_priority_flow(g, zones)
    after = _reachable_pairs(h, zones.entries, zones.criticals)

    survivor_actors: dict[str, int] = {}
    for src, dst in sorted(after):
        for a in _actors_on_path(h, src, dst, zones):
            survivor_actors[a] = survivor_actors.get(a, 0) + 1

    return CoverageResult(
        model=model,
        pairs_total=len(zones.entries) * len(zones.criticals),
        reachable_before=len(before),
        reachable_after=len(after),
        edges_removed=removed,
        edges_kept_via_actors=kept,
        surviving=sorted(after),
        survivor_actors=survivor_actors,
    )


def main(argv: list[str] | None = None) -> int:
    import argparse

    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--model", help="single model name (default: all configured)")
    ap.add_argument("--verbose", action="store_true", help="list surviving pairs")
    args = ap.parse_args(argv)

    specs = load_zones()
    names = [args.model] if args.model else sorted(specs)

    print(f"{'model':30}{'pairs':>7}{'before':>8}{'after':>7}{'removed':>9}   eliminated")
    print("-" * 78)
    for name in names:
        r = measure(name, specs[name])
        print(f"{r.model:30}{r.pairs_total:>7}{r.reachable_before:>8}"
              f"{r.reachable_after:>7}{r.edges_removed:>9}   "
              f"{r.share_eliminated * 100:5.1f}%")
        if r.survivor_actors:
            top = sorted(r.survivor_actors.items(), key=lambda kv: -kv[1])
            print("      residual paths run through: "
                  + ", ".join(f"{k} ({v})" for k, v in top))
        if args.verbose:
            for s, d in r.surviving:
                print(f"        survives: {s} -> {d}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
