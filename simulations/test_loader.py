"""Tests for loader.py — graphdb path resolution and in-memory snapshot parsing."""

import base64

import pytest


from simulations import loader
from simulations.loader import decode_prop, one_way_edges, parse_snapshot_dict


def _enc(s: str) -> dict:
    return {"Type": 0, "Data": base64.b64encode(s.encode()).decode()}


def _node(i: int, name: str, node_type: str = "technical") -> dict:
    return {"ID": i, "Labels": ["Technical"],
            "Properties": {"name": _enc(name), "node_type": _enc(node_type)}}


def _edge(i: int, a: int, b: int, t: str = "TECHNICAL") -> dict:
    return {"ID": i, "FromNodeID": a, "ToNodeID": b, "Type": t}


SNAP = {
    "Nodes": {"1": _node(1, "PLC"), "2": _node(2, "SCADA"), "3": _node(3, "Eng", "human")},
    # Bidirectional pair 1<->2 plus a one-way HUMAN_ACCESS edge.
    "Edges": {"10": _edge(10, 1, 2), "11": _edge(11, 2, 1), "12": _edge(12, 3, 2, "HUMAN_ACCESS")},
}


class TestDecodeProp:
    def test_decodes(self):
        assert decode_prop(SNAP["Nodes"]["1"], "name") == "PLC"

    def test_missing_key_returns_default(self):
        assert decode_prop(SNAP["Nodes"]["1"], "level", "n/a") == "n/a"

    def test_missing_properties_returns_default(self):
        assert decode_prop({"ID": 1}, "name") == ""


class TestParseSnapshotDict:
    def test_nodes_and_names(self):
        g = parse_snapshot_dict(SNAP, name="t")
        assert g.name == "t"
        assert sorted(n.name for n in g.nodes) == ["Eng", "PLC", "SCADA"]

    def test_bidirectional_pairs_collapse(self):
        g = parse_snapshot_dict(SNAP)
        assert len(g.edges_by_type("TECHNICAL")) == 1
        assert len(g.edges_by_type("HUMAN_ACCESS")) == 1

    def test_default_name(self):
        assert parse_snapshot_dict(SNAP).name == "in_memory"


class TestGraphdbPath:
    def test_env_override(self, monkeypatch, tmp_path):
        monkeypatch.setenv(loader.GRAPHDB_PATH_ENV, str(tmp_path))
        assert loader.resolve_graphdb_path() == tmp_path

    def test_prefers_existing_candidate(self, monkeypatch, tmp_path):
        monkeypatch.delenv(loader.GRAPHDB_PATH_ENV, raising=False)
        missing, present = tmp_path / "old", tmp_path / "new"
        present.mkdir()
        assert loader.resolve_graphdb_path((missing, present)) == present

    def test_falls_back_to_first_candidate(self, monkeypatch, tmp_path):
        monkeypatch.delenv(loader.GRAPHDB_PATH_ENV, raising=False)
        a, b = tmp_path / "a", tmp_path / "b"
        assert loader.resolve_graphdb_path((a, b)) == a


def _write_model(root, model):
    import json
    (root / model).mkdir(parents=True)
    (root / model / "snapshot.json").write_text(json.dumps(SNAP))


class TestSnapshotLookup:
    """The directory is chosen per model, not once for every model.

    graphdb moved its tracked models under examples/, but a model built
    locally (water_utility_composed) still lives in the legacy data/ tree.
    Choosing the first directory that exists hid it, and the test that reads
    it failed on any machine with both trees.
    """

    def test_a_model_only_in_a_later_candidate_is_found(self, monkeypatch, tmp_path):
        monkeypatch.delenv(loader.GRAPHDB_PATH_ENV, raising=False)
        first, legacy = tmp_path / "examples", tmp_path / "data"
        first.mkdir()
        _write_model(legacy, "composed")
        monkeypatch.setattr(loader, "GRAPHDB_CANDIDATES", (first, legacy))
        assert loader.load_snapshot("composed").name == "composed"

    def test_an_earlier_candidate_wins_when_both_have_the_model(self, monkeypatch, tmp_path):
        monkeypatch.delenv(loader.GRAPHDB_PATH_ENV, raising=False)
        first, legacy = tmp_path / "examples", tmp_path / "data"
        _write_model(first, "m")
        _write_model(legacy, "m")
        monkeypatch.setattr(loader, "GRAPHDB_CANDIDATES", (first, legacy))
        assert loader.snapshot_path("m") == first / "m" / "snapshot.json"

    def test_an_explicit_directory_is_not_searched_past(self, monkeypatch, tmp_path):
        monkeypatch.delenv(loader.GRAPHDB_PATH_ENV, raising=False)
        first, legacy = tmp_path / "examples", tmp_path / "data"
        first.mkdir()
        _write_model(legacy, "composed")
        monkeypatch.setattr(loader, "GRAPHDB_CANDIDATES", (first, legacy))
        with pytest.raises(FileNotFoundError, match=str(first)):
            loader.load_snapshot("composed", first)

    def test_the_env_override_is_not_searched_past(self, monkeypatch, tmp_path):
        first, legacy = tmp_path / "examples", tmp_path / "data"
        first.mkdir()
        _write_model(legacy, "composed")
        monkeypatch.setenv(loader.GRAPHDB_PATH_ENV, str(first))
        monkeypatch.setattr(loader, "GRAPHDB_CANDIDATES", (first, legacy))
        with pytest.raises(FileNotFoundError, match=str(first)):
            loader.load_snapshot("composed")


class TestSymmetry:
    """Principle 2c (undirected BC == Lean bcNorm) needs symmetric edge pairs."""

    def test_detects_one_way_edge(self):
        assert one_way_edges(SNAP) == [(3, 2, "HUMAN_ACCESS")]

    def test_symmetric_pair_not_reported(self):
        assert (1, 2, "TECHNICAL") not in one_way_edges(SNAP)

    @pytest.mark.parametrize("model", [
        "steves_utility", "steves_utility_no_steve", "chemical_facility",
        "water_flat", "water_vlan", "telecom",
    ])
    def test_reference_models_are_symmetric(self, model):
        import json
        path = loader.GRAPHDB_PATH / model / "snapshot.json"
        if not path.exists():
            pytest.skip(f"snapshot not available: {path}")
        assert one_way_edges(json.loads(path.read_text())) == []
