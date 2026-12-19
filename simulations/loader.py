"""Load OT/ICS network snapshots from graphdb JSON format."""
import base64
import json
import os
from dataclasses import dataclass
from pathlib import Path
from typing import Optional

GRAPHDB_PATH_ENV = "GTSMDN_GRAPHDB_DATA"

_GRAPHDB_ROOT = Path(__file__).parent.parent.parent / "graphdb"
# The public companion repo bundles the models, so look beside this package
# first. graphdb moved its copies under examples/; the legacy location is kept
# as a fallback for older checkouts of the sibling repo.
GRAPHDB_CANDIDATES = (
    Path(__file__).parent.parent / "models" / "data",
    _GRAPHDB_ROOT / "examples" / "ot-representative-models" / "data",
    _GRAPHDB_ROOT / "data",
)


def resolve_graphdb_path(candidates: tuple = GRAPHDB_CANDIDATES) -> Path:
    """Directory holding <model>/snapshot.json.

    $GTSMDN_GRAPHDB_DATA wins; otherwise the first candidate that exists.
    If none exists, the first candidate is returned so the eventual
    FileNotFoundError names the expected location.
    """
    override = os.environ.get(GRAPHDB_PATH_ENV)
    if override:
        return Path(override)
    for c in candidates:
        if c.is_dir():
            return c
    return candidates[0]


GRAPHDB_PATH = resolve_graphdb_path()


@dataclass
class Node:
    id: int
    labels: list
    node_type: str  # technical, human, process, external
    level: str      # L0_Process, L1_Control, ..., Human, Process
    name: str
    function: str = ""


@dataclass
class Edge:
    id: int
    from_id: int
    to_id: int
    edge_type: str  # TECHNICAL, HUMAN_ACCESS, PROCESS, ...
    weight: float = 1.0


@dataclass
class OTGraph:
    name: str
    nodes: list
    edges: list  # deduplicated logical edges (undirected)

    def nodes_by_type(self, node_type: str) -> list:
        return [n for n in self.nodes if n.node_type == node_type]

    def edges_by_type(self, edge_type: str) -> list:
        return [e for e in self.edges if e.edge_type == edge_type]

    def node_by_name(self, name: str) -> Optional[Node]:
        for n in self.nodes:
            if n.name == name:
                return n
        return None


def _decode(value: dict) -> str:
    return base64.b64decode(value["Data"]).decode("utf-8")


def decode_prop(raw_node: dict, key: str, default: str = "") -> str:
    """Decode a base64 graphdb property of a raw snapshot node, or `default`."""
    prop = raw_node.get("Properties", {}).get(key)
    return _decode(prop) if prop else default


def _parse_nodes(raw: dict) -> list:
    nodes = []
    for node_id, data in raw.items():
        props = data.get("Properties", {})
        nodes.append(Node(
            id=data["ID"],
            labels=data.get("Labels", []),
            node_type=_decode(props["node_type"]) if "node_type" in props else "",
            level=_decode(props["level"]) if "level" in props else "",
            name=_decode(props["name"]) if "name" in props else f"node_{node_id}",
            function=_decode(props["function"]) if "function" in props else "",
        ))
    return nodes


def _parse_edges(raw: dict) -> list:
    """Parse and deduplicate bidirectional edge pairs into logical undirected edges."""
    seen = set()
    edges = []
    for data in raw.values():
        a, b = data["FromNodeID"], data["ToNodeID"]
        key = (min(a, b), max(a, b), data["Type"])
        if key in seen:
            continue
        seen.add(key)
        edges.append(Edge(
            id=data["ID"],
            from_id=a,
            to_id=b,
            edge_type=data["Type"],
            weight=data.get("Weight", 1.0),
        ))
    return edges


def one_way_edges(data: dict) -> list:
    """(from, to, type) for every directed edge whose reverse is missing.

    The loader undirects every edge, so BC on a graph with one-way edges would
    silently differ from Lean's directed bcNorm.
    """
    present = {(e["FromNodeID"], e["ToNodeID"], e["Type"]) for e in data["Edges"].values()}
    return sorted(k for k in present if (k[1], k[0], k[2]) not in present)


def snapshot_path(model_name: str, graphdb_path: Path | None = None) -> Path:
    """Where `<model>/snapshot.json` is read from.

    An explicit directory, or $GTSMDN_GRAPHDB_DATA, is used as given. Otherwise
    the first candidate that holds *this model* wins. Choosing one directory
    for every model hid a model that only the legacy tree holds.
    """
    if graphdb_path is not None:
        return graphdb_path / model_name / "snapshot.json"
    override = os.environ.get(GRAPHDB_PATH_ENV)
    if override:
        return Path(override) / model_name / "snapshot.json"
    for c in GRAPHDB_CANDIDATES:
        path = c / model_name / "snapshot.json"
        if path.exists():
            return path
    return resolve_graphdb_path() / model_name / "snapshot.json"


def load_snapshot(model_name: str, graphdb_path: Path | None = None) -> OTGraph:
    """Load a graph snapshot by model name, e.g. 'steves_utility'."""
    path = snapshot_path(model_name, graphdb_path)
    if not path.exists():
        raise FileNotFoundError(f"No snapshot at {path}")
    with path.open() as f:
        data = json.load(f)
    return parse_snapshot_dict(data, name=model_name)


def parse_snapshot_dict(data: dict, name: str = "in_memory") -> OTGraph:
    """Build an OTGraph from an in-memory snapshot dict (builder/compose output).

    Bidirectional edge pairs collapse to one logical undirected edge. Because
    SnapshotBuilder emits symmetric pairs, undirected NetworkX BC on this graph
    equals Lean's directed FinDigraph.bcNorm.
    """
    return OTGraph(
        name=name,
        nodes=_parse_nodes(data["Nodes"]),
        edges=_parse_edges(data["Edges"]),
    )


def available_models(graphdb_path: Path = GRAPHDB_PATH) -> list:
    return [p.parent.name for p in graphdb_path.glob("*/snapshot.json")]


if __name__ == "__main__":
    models = available_models()
    print(f"Available models: {models}\n")
    for name in sorted(models):
        try:
            g = load_snapshot(name)
            tech = len(g.edges_by_type("TECHNICAL"))
            human = len(g.edges_by_type("HUMAN_ACCESS"))
            process = len(g.edges_by_type("PROCESS"))
            print(f"{name:40s}  nodes={len(g.nodes):3d}  "
                  f"tech={tech:3d}  human={human:3d}  process={process:3d}")
        except Exception as e:
            print(f"{name}: ERROR {e}")
