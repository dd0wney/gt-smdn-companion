"""Certified Priority Flow checker: architecture export → Lean certificate.

Workflow
--------
1. An architecture is exported as JSON: named systems with integer
   priorities, plus directed data flows.
2. ``certify`` translates the export into a ``GTSMDN.ArchSpec`` literal in a
   generated module under ``lean4-proofs/Certify/`` whose key theorem is
   ``spec.check = true := by decide``.
3. ``lake build Certify.Cert_<name>`` is the gate. If it compiles, the Lean
   *kernel* has evaluated the executable flow-rule audit, and the proven
   soundness theorems (``GTSMDN.ArchSpec.toArch`` → ``no_upstream`` /
   ``flow_acyclic`` / ``reaches_antisymm``) apply to this concrete
   architecture: a machine-checked guarantee that no upstream attack path
   exists in the exported model.

The Python ``precheck_downhill`` is advisory UX only — it produces readable
error messages before Lean is invoked. Truth is decided by the kernel
(``decide``; never ``native_decide``, which would add the
``Lean.ofReduceBool`` axiom and fail the project's soundness audit).

Export schema::

    {
      "name": "purdue_demo",                     # Lean identifier-safe
      "systems": [{"name": "PLC", "priority": 1000}, ...],
      "flows": [["PLC", "SCADA"], ...]
    }
"""
from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
from dataclasses import dataclass
from pathlib import Path
from typing import List, Tuple

_MODULE_NAME = re.compile(r"^[A-Za-z][A-Za-z0-9_]*$")
_BAD_AXIOMS = ("ofReduceBool", "ofReduceNat", "sorryAx")


class CertifyError(Exception):
    """Raised when an export is malformed or fails the advisory pre-check."""


@dataclass(frozen=True)
class ArchExport:
    """Validated architecture export."""

    name: str
    systems: List[Tuple[str, int]]
    flows: List[Tuple[str, str]]


@dataclass(frozen=True)
class CertResult:
    """Outcome of a certification attempt."""

    success: bool
    module: str
    lean_file: Path
    detail: str


def load_export(path: Path) -> ArchExport:
    """Parse and validate an architecture export JSON file."""
    try:
        raw = json.loads(Path(path).read_text())
    except (OSError, json.JSONDecodeError) as e:
        raise CertifyError(f"cannot read export {path}: {e}") from e

    name = raw.get("name")
    if not isinstance(name, str) or not _MODULE_NAME.match(name):
        raise CertifyError(
            f"export name {name!r} must be a Lean-identifier-safe string "
            "([A-Za-z][A-Za-z0-9_]*)"
        )

    systems: List[Tuple[str, int]] = []
    seen = set()
    for entry in raw.get("systems", []):
        sys_name = entry.get("name")
        prio = entry.get("priority")
        if not isinstance(sys_name, str) or not sys_name:
            raise CertifyError(f"system entry {entry!r} missing a name")
        # bool is an int subclass; reject it explicitly.
        if isinstance(prio, bool) or not isinstance(prio, int):
            raise CertifyError(
                f"system {sys_name!r}: priority {prio!r} must be an integer "
                "(criticality tier)"
            )
        if sys_name in seen:
            raise CertifyError(f"duplicate system name {sys_name!r}")
        seen.add(sys_name)
        systems.append((sys_name, prio))
    if not systems:
        raise CertifyError("export declares no systems")

    flows: List[Tuple[str, str]] = []
    for entry in raw.get("flows", []):
        if not (isinstance(entry, list) and len(entry) == 2
                and all(isinstance(x, str) for x in entry)):
            raise CertifyError(f"flow entry {entry!r} must be [from, to]")
        flows.append((entry[0], entry[1]))

    return ArchExport(name=name, systems=systems, flows=flows)


def precheck_downhill(export: ArchExport) -> List[str]:
    """Advisory replica of ``ArchSpec.check``: returns human-readable
    problems (empty list = expected to certify). The Lean kernel remains
    the authority; this only exists for good error messages."""
    prio = dict(export.systems)
    problems = []
    for src, dst in export.flows:
        if src not in prio:
            problems.append(f"flow ({src!r} -> {dst!r}): {src!r} is not a declared system")
        elif dst not in prio:
            problems.append(f"flow ({src!r} -> {dst!r}): {dst!r} is not a declared system")
        elif not prio[dst] < prio[src]:
            problems.append(
                f"flow ({src!r} -> {dst!r}) is not strictly downhill: "
                f"priority({src}) = {prio[src]} must exceed priority({dst}) = {prio[dst]}"
            )
    return problems


def _lean_str(s: str) -> str:
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"') + '"'


def lean_module_source(export: ArchExport) -> str:
    """Render the certificate module for an export."""
    priorities = ", ".join(f"({_lean_str(n)}, {p})" for n, p in export.systems)
    flows = ", ".join(f"({_lean_str(a)}, {_lean_str(b)})" for a, b in export.flows)
    ns = f"Certify.Cert_{export.name}"
    return f"""/-
  Generated by scripts/priority_flow/certify.py — do not edit by hand.
  Architecture export: {export.name}
-/
import GTSMDN.PriorityFlowChecker

namespace {ns}

open GTSMDN

/-- Concrete architecture export `{export.name}`. -/
def spec : ArchSpec where
  priorities := [{priorities}]
  flows := [{flows}]

/-- Kernel-evaluated Priority Flow audit. If this compiles, every exported
flow runs strictly downhill in priority. -/
theorem checked : spec.check = true := by decide

/-- The export realizes a `PriorityFlowArch`; the Appendix D.2.1 theorems
(`no_upstream`, `flow_acyclic`, `reaches_antisymm`) hold for it. -/
noncomputable def arch : PriorityFlowArch := spec.toArch checked

#print axioms checked

end {ns}
"""


def gtsmdn_is_built(repo_root: Path) -> bool:
    """Is the module a certificate imports actually compiled in this checkout?

    ``lake build`` against an unbuilt mathlib compiles the world and can run
    for hours, so callers use this to skip rather than hang.

    The check targets ``GTSMDN/PriorityFlowChecker.olean`` specifically,
    because that is what ``lean_module_source`` imports. There is deliberately
    no top-level ``GTSMDN.olean`` to look for: the lakefile declares the
    library as ``globs := #[.submodules \\`GTSMDN]``, so lake emits the
    submodules and never a root artifact.
    """
    lean_root = Path(repo_root) / "lean4-proofs"
    built = lean_root / ".lake" / "build" / "lib" / "lean" / "GTSMDN"
    return (built / "PriorityFlowChecker.olean").exists()


def certify(export_path: Path, repo_root: Path, precheck: bool = True,
            timeout: float | None = 900) -> CertResult:
    """Generate and kernel-check a certificate for the export.

    Raises ``CertifyError`` on malformed exports or (when ``precheck``)
    on flows that visibly violate the rule. Returns a ``CertResult`` whose
    ``success`` reflects the ``lake build`` outcome. A build that exceeds
    ``timeout`` seconds returns an unsuccessful result rather than hanging;
    pass ``timeout=None`` to wait indefinitely.
    """
    export = load_export(export_path)

    if precheck:
        problems = precheck_downhill(export)
        if problems:
            raise CertifyError(
                "export fails the Priority Flow pre-check:\n  "
                + "\n  ".join(problems)
            )

    lean_root = Path(repo_root) / "lean4-proofs"
    cert_dir = lean_root / "Certify"
    cert_dir.mkdir(exist_ok=True)
    module = f"Certify.Cert_{export.name}"
    lean_file = cert_dir / f"Cert_{export.name}.lean"
    lean_file.write_text(lean_module_source(export))

    try:
        proc = subprocess.run(
            ["lake", "build", module],
            cwd=lean_root,
            capture_output=True,
            text=True,
            check=False,
            timeout=timeout,
        )
    except subprocess.TimeoutExpired:
        return CertResult(
            success=False,
            module=module,
            lean_file=lean_file,
            detail=(f"lake build exceeded {timeout}s. This usually means mathlib "
                    "is not built in this checkout; run `lake exe cache get` in "
                    "lean4-proofs first."),
        )
    detail = proc.stdout + proc.stderr

    success = proc.returncode == 0
    if success and any(ax in detail for ax in _BAD_AXIOMS):
        success = False
        detail += "\nREJECTED: certificate depends on a non-standard axiom."

    return CertResult(success=success, module=module, lean_file=lean_file, detail=detail)


def main(argv: List[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Certify an architecture export against the Priority Flow rule"
    )
    parser.add_argument("export", type=Path, help="architecture export JSON")
    parser.add_argument(
        "--repo-root",
        type=Path,
        default=Path(__file__).resolve().parents[2],
        help="repository root (default: inferred)",
    )
    parser.add_argument(
        "--no-precheck",
        action="store_true",
        help="skip the advisory Python pre-check and go straight to Lean",
    )
    args = parser.parse_args(argv)

    try:
        result = certify(args.export, args.repo_root, precheck=not args.no_precheck)
    except CertifyError as e:
        print(f"REJECTED: {e}", file=sys.stderr)
        return 2

    if result.success:
        print(f"CERTIFIED: {result.module} ({result.lean_file})")
        print(
            "The Lean kernel verified the Priority Flow audit; no_upstream, "
            "flow_acyclic and reaches_antisymm hold for this architecture."
        )
        return 0

    print(f"FAILED: {result.module} did not certify.", file=sys.stderr)
    print(result.detail, file=sys.stderr)
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
