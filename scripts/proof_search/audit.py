"""Project-wide soundness sweep: `#print axioms` for every GTSMDN declaration.

Enumerates declarations *Lean-natively* (over `env.constants`, via
`collectAxioms`) rather than by regex over source, so a `private` or
`section`-nested theorem cannot hide from the gate. This is the sweep that would
have caught the unsound B.7.6b axiom. Python owns the clean/unclean decision
(reusing `axioms_are_clean`), so "clean" means the same thing here as in the
oracle.
"""
from __future__ import annotations
import argparse
import re
import subprocess
import sys
from pathlib import Path
from typing import Dict, List, Tuple

from scripts.proof_search.validate import axioms_are_clean


def discover_modules(lean_root: Path) -> List[str]:
    """Every module under GTSMDN/, from the source tree.

    Derived rather than listed: with a hand-kept list, a new module was skipped
    silently while the report still said "all clean".
    """
    modules = sorted(
        ".".join(f.relative_to(lean_root).with_suffix("").parts)
        for f in (lean_root / "GTSMDN").rglob("*.lean")
    )
    if not modules:
        raise FileNotFoundError(f"no GTSMDN modules under {lean_root}")
    return modules


# Meta program: print `AXIOMS <name> : [a, b, c]` for every theorem-typed
# constant under the GTSMDN namespace. Python classifies the lists.
# NB: this is Lean source with `m!"{...}"` interpolations — assemble it with
# string concatenation, never str.format (those braces are not Python fields).
_AUDIT_BODY = """
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mut n := 0
  for (name, info) in env.constants.toList do
    if (`GTSMDN).isPrefixOf name && !name.isInternal then
      match info with
      | .thmInfo _ =>
        let axs ← liftCoreM (Lean.collectAxioms name)
        logInfo m!"AXIOMS {name} : {axs.toList}"
        n := n + 1
      | _ => pure ()
  logInfo m!"AUDITED {n}"
"""


def _audit_source(lean_root: Path) -> str:
    imports = "\n".join(f"import {m}" for m in discover_modules(lean_root))
    return imports + "\n" + _AUDIT_BODY


_LINE = re.compile(r"AXIOMS\s+(\S+)\s*:\s*\[(.*?)\]")


def parse_audit_output(text: str) -> Dict[str, List[str]]:
    """Map theorem full-name -> its axiom list, from the meta program's output."""
    out: Dict[str, List[str]] = {}
    for m in _LINE.finditer(text):
        name = m.group(1)
        inner = m.group(2).strip()
        axs = [a.strip() for a in inner.split(",") if a.strip()] if inner else []
        out[name] = axs
    return out


def render_soundness_report(results: Dict[str, List[str]]) -> Tuple[str, bool]:
    """Return (markdown, all_clean). Gate fails if any decl is unclean."""
    unclean = {n: ax for n, ax in results.items() if not axioms_are_clean(ax)}
    all_clean = not unclean
    lines: List[str] = []
    lines.append("# GTSMDN soundness sweep")
    lines.append("")
    lines.append(f"- Declarations audited: **{len(results)}**")
    lines.append(f"- Unclean (non-standard axioms): **{len(unclean)}**")
    lines.append(f"- Gate: {'✅ PASS' if all_clean else '❌ FAIL'}")
    lines.append("")
    lines.append("Standard axioms: `propext, Classical.choice, Quot.sound`.")
    lines.append("")
    if unclean:
        lines.append("## ❌ Unclean declarations")
        for name in sorted(unclean):
            offenders = [a for a in unclean[name] if not axioms_are_clean([a])]
            lines.append(f"- `{name}` — non-standard: `{', '.join(offenders)}`")
        lines.append("")
    lines.append("## All declarations")
    for name in sorted(results):
        mark = "" if axioms_are_clean(results[name]) else " ⚠"
        axs = ", ".join(results[name]) or "(none)"
        lines.append(f"- `{name}`{mark}: {axs}")
    lines.append("")
    return "\n".join(lines), all_clean


def run_audit(lean_root: Path, timeout: int = 300) -> Dict[str, List[str]]:
    """Write the meta program, run it once via `lake env lean`, parse output."""
    search_dir = lean_root / "Search"
    search_dir.mkdir(exist_ok=True)
    audit_file = search_dir / "_Audit.lean"
    audit_file.write_text(_audit_source(lean_root), encoding="utf-8")
    try:
        r = subprocess.run(
            ["lake", "env", "lean", str(audit_file)],
            cwd=lean_root, capture_output=True, text=True, timeout=timeout,
        )
    finally:
        audit_file.unlink(missing_ok=True)
    return parse_audit_output((r.stdout or "") + "\n" + (r.stderr or ""))


def main(argv: List[str]) -> int:
    ap = argparse.ArgumentParser(description="GTSMDN soundness sweep (#print axioms for every decl).")
    ap.add_argument("--lean-root", default="lean4-proofs")
    ap.add_argument("-o", "--out", default="docs/audits/proof-search-soundness.md")
    args = ap.parse_args(argv)

    results = run_audit(Path(args.lean_root).resolve())
    if not results:
        print("audit produced no results (build the GTSMDN modules first?)", file=sys.stderr)
        return 2
    md, all_clean = render_soundness_report(results)
    out = Path(args.out)
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(md, encoding="utf-8")
    print(f"audited {len(results)} decl(s); {'all clean' if all_clean else 'UNCLEAN FOUND'} -> {out}",
          file=sys.stderr)
    return 0 if all_clean else 1


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
