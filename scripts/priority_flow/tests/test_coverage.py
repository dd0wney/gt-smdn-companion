"""Tests for the Priority Flow coverage measurement.

The headline numbers this module protects are quoted in Chapters 1, 6 and 8,
so the tests are written to catch a silent change in any of them. Several
tests exist purely to prove the instrument can report the opposite result --
a measurement that can only ever return "eliminated" would be worthless.
"""
from __future__ import annotations

import dataclasses

import networkx as nx
import pytest

from scripts.priority_flow.coverage import (
    CoverageResult,
    ZoneSpec,
    _reachable_pairs,
    enforce_priority_flow,
    load_graph,
    load_zones,
    measure,
)

SPECS = load_zones()


# --------------------------------------------------------------------------
# The zone assignment must actually describe the model it claims to describe.
# --------------------------------------------------------------------------

@pytest.mark.parametrize("model", sorted(SPECS))
def test_every_node_has_a_priority(model: str) -> None:
    g = load_graph(model)
    missing = set(g.nodes()) - set(SPECS[model].priority)
    assert not missing, f"{model}: nodes with no zone assignment: {sorted(missing)}"


@pytest.mark.parametrize("model", sorted(SPECS))
def test_entries_and_criticals_exist(model: str) -> None:
    g = load_graph(model)
    z = SPECS[model]
    assert z.entries <= set(g.nodes()), f"{model}: unknown entry node"
    assert z.criticals <= set(g.nodes()), f"{model}: unknown critical node"
    assert not (z.entries & z.criticals), f"{model}: a node is both entry and critical"


@pytest.mark.parametrize("model", sorted(SPECS))
def test_actors_are_a_subset_of_the_graph(model: str) -> None:
    g = load_graph(model)
    assert SPECS[model].actors <= set(g.nodes())


# --------------------------------------------------------------------------
# Enforcement semantics.
# --------------------------------------------------------------------------

@pytest.mark.parametrize("model", sorted(SPECS))
def test_enforcement_removes_only_uphill_technical_edges(model: str) -> None:
    z = SPECS[model]
    g = load_graph(model)
    h, _, _ = enforce_priority_flow(g, z)
    for src, dst in set(g.edges()) - set(h.edges()):
        assert z.priority[dst] > z.priority[src], "removed a non-uphill edge"
        assert not z.is_actor(src) and not z.is_actor(dst), "removed an actor edge"


@pytest.mark.parametrize("model", sorted(SPECS))
def test_no_uphill_technical_edge_survives(model: str) -> None:
    """After enforcement, every remaining uphill edge must touch an actor."""
    z = SPECS[model]
    h, _, _ = enforce_priority_flow(load_graph(model), z)
    for src, dst in h.edges():
        if z.priority[dst] > z.priority[src]:
            assert z.is_actor(src) or z.is_actor(dst), (
                f"uphill technical edge survived: {src} -> {dst}")


@pytest.mark.parametrize("model", sorted(SPECS))
def test_enforcement_never_adds_reachability(model: str) -> None:
    z = SPECS[model]
    r = measure(model, z)
    assert r.reachable_after <= r.reachable_before


# --------------------------------------------------------------------------
# Instrument verification: prove it can report both outcomes.
# --------------------------------------------------------------------------

def _spec(priority, actors, entries, criticals) -> ZoneSpec:
    return ZoneSpec("synthetic", priority, frozenset(actors),
                    frozenset(entries), frozenset(criticals))


def _measure_graph(g: nx.DiGraph, z: ZoneSpec) -> CoverageResult:
    before = _reachable_pairs(g, z.entries, z.criticals)
    h, removed, kept = enforce_priority_flow(g, z)
    after = _reachable_pairs(h, z.entries, z.criticals)
    return CoverageResult("synthetic", len(z.entries) * len(z.criticals),
                          len(before), len(after), removed, kept)


def test_instrument_reports_total_elimination() -> None:
    """A purely technical uphill chain must be cut completely."""
    g = nx.DiGraph([("IT", "BOUNDARY"), ("BOUNDARY", "PLC")])
    z = _spec({"IT": 100, "BOUNDARY": 500, "PLC": 900}, [], ["IT"], ["PLC"])
    r = _measure_graph(g, z)
    assert r.reachable_before == 1
    assert r.share_eliminated == 1.0


def test_instrument_reports_zero_elimination_when_a_person_bridges() -> None:
    """The same chain, with a human on the boundary, must survive intact."""
    g = nx.DiGraph([("IT", "Bridger"), ("Bridger", "PLC")])
    z = _spec({"IT": 100, "Bridger": 100, "PLC": 900}, ["Bridger"], ["IT"], ["PLC"])
    r = _measure_graph(g, z)
    assert r.reachable_before == 1
    assert r.share_eliminated == 0.0
    assert r.edges_kept_via_actors == 1


def test_downhill_only_graph_loses_no_edges() -> None:
    g = nx.DiGraph([("PLC", "Historian"), ("Historian", "IT")])
    z = _spec({"PLC": 900, "Historian": 700, "IT": 100}, [], ["IT"], ["PLC"])
    r = _measure_graph(g, z)
    assert r.edges_removed == 0
    assert r.reachable_before == 0  # nothing to eliminate; already unreachable


def test_actor_exemption_is_what_drives_the_residue() -> None:
    """Sensitivity check on the load-bearing assumption.

    Re-running the utility model with the actor exemption switched off must
    raise elimination to complete. If it does not, the residue is coming from
    somewhere other than the human bridges and the interpretation is wrong.
    """
    z = SPECS["steves_utility"]
    with_actors = measure("steves_utility", z)
    without = measure("steves_utility", dataclasses.replace(z, actors=frozenset()))
    assert with_actors.share_eliminated < 1.0
    assert without.share_eliminated == 1.0


# --------------------------------------------------------------------------
# The published numbers.
# --------------------------------------------------------------------------

def test_utility_with_steve_eliminates_half() -> None:
    r = measure("steves_utility", SPECS["steves_utility"])
    assert r.reachable_before == 18
    assert r.reachable_after == 9
    assert r.share_eliminated == pytest.approx(0.5)


def test_removing_steve_achieves_full_elimination() -> None:
    r = measure("steves_utility_without_steve", SPECS["steves_utility_without_steve"])
    assert r.reachable_before == 18
    assert r.reachable_after == 0
    assert r.share_eliminated == 1.0


def test_chemical_facility_eliminates_nothing() -> None:
    """Two human bridges defeat the boundary entirely, despite 9 cut edges."""
    r = measure("chemical_facility", SPECS["chemical_facility"])
    assert r.edges_removed == 9
    assert r.reachable_before == 15
    assert r.reachable_after == 15
    assert r.share_eliminated == 0.0


def test_residue_runs_through_named_people() -> None:
    r = measure("steves_utility", SPECS["steves_utility"])
    assert "Steve" in r.survivor_actors
    assert r.survivor_actors["Steve"] == 9
