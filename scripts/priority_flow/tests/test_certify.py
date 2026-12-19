"""Tests for the Priority Flow certifier.

Fast tests cover JSON validation, the advisory pre-check, and Lean source
generation (pure functions, no lake). The end-to-end tests invoke
`lake build Certify.<module>` and are the real gate: the Lean kernel — not
the Python pre-check — decides whether a certificate is issued.
"""
from __future__ import annotations

import json
import shutil
from pathlib import Path

import pytest

from scripts.priority_flow.certify import (
    ArchExport,
    CertifyError,
    certify,
    gtsmdn_is_built,
    lean_module_source,
    load_export,
    precheck_downhill,
)

REPO_ROOT = Path(__file__).resolve().parents[3]

# The end-to-end tests shell out to `lake build`. Against an unbuilt mathlib
# that compiles the world and runs for hours, so guard on the built artifact
# rather than on `lake` merely being installed. Restore it with:
#     cd lean4-proofs && lake exe cache get && lake build GTSMDN
needs_lean = pytest.mark.skipif(
    shutil.which("lake") is None or not gtsmdn_is_built(REPO_ROOT),
    reason="GTSMDN not built; run `lake exe cache get && lake build GTSMDN` in lean4-proofs",
)

GOOD_EXPORT = {
    "name": "purdue_demo",
    "systems": [
        {"name": "PLC", "priority": 1000},
        {"name": "SCADA", "priority": 100},
        {"name": "Historian", "priority": 10},
    ],
    "flows": [["PLC", "SCADA"], ["SCADA", "Historian"], ["PLC", "Historian"]],
}


def _write_export(tmp_path: Path, data: dict) -> Path:
    p = tmp_path / "export.json"
    p.write_text(json.dumps(data))
    return p


# ---------------------------------------------------------------- loading


def test_load_export_roundtrip(tmp_path):
    export = load_export(_write_export(tmp_path, GOOD_EXPORT))
    assert export.name == "purdue_demo"
    assert export.systems == [("PLC", 1000), ("SCADA", 100), ("Historian", 10)]
    assert export.flows == [
        ("PLC", "SCADA"),
        ("SCADA", "Historian"),
        ("PLC", "Historian"),
    ]


def test_load_export_rejects_duplicate_system(tmp_path):
    data = dict(GOOD_EXPORT, systems=GOOD_EXPORT["systems"] + [{"name": "PLC", "priority": 5}])
    with pytest.raises(CertifyError, match="duplicate"):
        load_export(_write_export(tmp_path, data))


def test_load_export_rejects_non_integer_priority(tmp_path):
    data = dict(GOOD_EXPORT, systems=[{"name": "PLC", "priority": 1.5}])
    with pytest.raises(CertifyError, match="integer"):
        load_export(_write_export(tmp_path, data))


def test_load_export_rejects_bad_module_name(tmp_path):
    data = dict(GOOD_EXPORT, name="bad name!")
    with pytest.raises(CertifyError, match="name"):
        load_export(_write_export(tmp_path, data))


# ---------------------------------------------------------------- pre-check


def test_precheck_passes_good_export():
    export = ArchExport(
        name="ok",
        systems=[("A", 2), ("B", 1)],
        flows=[("A", "B")],
    )
    assert precheck_downhill(export) == []


def test_precheck_flags_uphill_flow():
    export = ArchExport(
        name="uphill",
        systems=[("A", 1), ("B", 2)],
        flows=[("A", "B")],
    )
    problems = precheck_downhill(export)
    assert len(problems) == 1
    assert "A" in problems[0] and "B" in problems[0]


def test_precheck_flags_equal_priority_flow():
    export = ArchExport(
        name="flat",
        systems=[("A", 1), ("B", 1)],
        flows=[("A", "B")],
    )
    assert len(precheck_downhill(export)) == 1


def test_precheck_flags_undeclared_endpoint():
    export = ArchExport(name="ghost", systems=[("A", 1)], flows=[("A", "Ghost")])
    problems = precheck_downhill(export)
    assert len(problems) == 1
    assert "Ghost" in problems[0]


# ---------------------------------------------------------------- generation


def test_lean_module_source_shape():
    export = ArchExport(
        name="purdue_demo",
        systems=[("PLC", 1000), ("SCADA", 100)],
        flows=[("PLC", "SCADA")],
    )
    src = lean_module_source(export)
    assert "import GTSMDN.PriorityFlowChecker" in src
    assert 'priorities := [("PLC", 1000), ("SCADA", 100)]' in src
    assert 'flows := [("PLC", "SCADA")]' in src
    assert "spec.check = true := by decide" in src
    assert "#print axioms checked" in src
    # Negative priorities and quoted names must survive generation.
    weird = ArchExport(name="w", systems=[('Q"x', -5)], flows=[])
    assert '("Q\\"x", -5)' in lean_module_source(weird)


# ---------------------------------------------------------------- end-to-end


@needs_lean
def test_certify_good_export_issues_certificate(tmp_path):
    path = _write_export(tmp_path, GOOD_EXPORT)
    result = certify(path, repo_root=REPO_ROOT)
    try:
        assert result.success, result.detail
        assert result.module == "Certify.Cert_purdue_demo"
        assert result.lean_file.exists()
        # Soundness gate: `decide` certificates must not smuggle in axioms
        # (native_decide would show Lean.ofReduceBool here).
        assert "ofReduceBool" not in result.detail
        assert "sorryAx" not in result.detail
    finally:
        result.lean_file.unlink(missing_ok=True)


@needs_lean
def test_certify_uphill_export_fails_at_lean_gate(tmp_path):
    """Even with the advisory pre-check disabled, the kernel refuses."""
    data = dict(
        GOOD_EXPORT,
        name="uphill_demo",
        flows=[["Historian", "PLC"]],
    )
    path = _write_export(tmp_path, data)
    result = certify(path, repo_root=REPO_ROOT, precheck=False)
    try:
        assert not result.success
    finally:
        result.lean_file.unlink(missing_ok=True)


def test_certify_uphill_export_rejected_by_precheck(tmp_path):
    data = dict(GOOD_EXPORT, name="uphill_pre", flows=[["Historian", "PLC"]])
    path = _write_export(tmp_path, data)
    with pytest.raises(CertifyError, match="Historian"):
        certify(path, repo_root=REPO_ROOT)
