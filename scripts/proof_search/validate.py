"""Lean compiler as the ground-truth oracle for proof-search candidates.

This is the ONLY component that produces truth. Everything else (provers,
raters, ELO) is heuristic. ``validate`` writes a candidate into the isolated
``Search`` lib, builds just that module (reusing the prebuilt Mathlib + GTSMDN
olean cache, ~16s), and reads ``#print axioms`` to enforce the soundness gate.

Candidate source convention (see SKILL.md): the two theorems live in a fixed
``Cand`` namespace so the validator can query them without coupling to the
generated module name, and generic names can't collide across modules:

    import GTSMDN.Entropy
    open GTSMDN GTSMDN.Entropy
    namespace Cand
    theorem candidate <strengthened sig> := by <proof>
    theorem implies_original <original sig> := by <derive from candidate>
    end Cand
"""
from __future__ import annotations
import argparse
import json
import re
import subprocess
import sys
from pathlib import Path
from typing import List, Optional

from scripts.proof_search.schema import Candidate, Verdict, STANDARD_AXIOMS

CAND_NAMESPACE = "Cand"
CANDIDATE_THM = f"{CAND_NAMESPACE}.candidate"
OBLIGATION_THM = f"{CAND_NAMESPACE}.implies_original"

_AXIOM_LINE = re.compile(r"depends on axioms:\s*\[(.*?)\]", re.DOTALL)


# --- pure helpers (no Lean toolchain) -------------------------------------

def parse_axioms(output: str) -> List[str]:
    """Extract the axiom list from `#print axioms` output ([] if none)."""
    if "does not depend on any axioms" in output:
        return []
    m = _AXIOM_LINE.search(output)
    if not m:
        return []
    inner = m.group(1).strip()
    if not inner:
        return []
    return [a.strip() for a in inner.split(",") if a.strip()]


def axioms_are_clean(axioms: List[str]) -> bool:
    """True iff every axiom is one of the three standard Mathlib axioms.

    A project-local ``axiom`` (the exact B.7.6b bug class) or ``sorryAx`` is
    therefore rejected.
    """
    return all(a in STANDARD_AXIOMS for a in axioms)


def parse_build_errors(output: str) -> List[str]:
    """Lake/Lean error lines (the prover's feedback signal); [] on success."""
    return [ln.strip() for ln in output.splitlines() if ln.lstrip().startswith("error:")]


def _module_name(candidate: Candidate) -> str:
    safe = re.sub(r"[^A-Za-z0-9_]", "_", candidate.id)
    if not safe or not safe[0].isalpha():
        safe = "C_" + safe
    return safe


# --- integration: the real oracle -----------------------------------------

def _print_axioms(lean_root: Path, module: str, full_name: str, timeout: int) -> Optional[List[str]]:
    """Run `#print axioms` on one declaration.

    Returns the axiom list on success ([] if none), or None when the query
    produced no *definitive* axiom output — which covers an unknown identifier
    AND a module that failed to build (its import errors, so `#print axioms`
    never runs). This makes "queryable" a reliable proxy for "this candidate
    compiled", so batched validation can attribute success per candidate without
    log-parsing.
    """
    qf = lean_root / "Search" / f"_axq_{full_name.replace('.', '_')}.lean"
    qf.write_text(f"import {module}\n#print axioms {full_name}\n", encoding="utf-8")
    try:
        r = subprocess.run(
            ["lake", "env", "lean", str(qf)],
            cwd=lean_root, capture_output=True, text=True, timeout=timeout,
        )
    finally:
        qf.unlink(missing_ok=True)
    out = (r.stdout or "") + "\n" + (r.stderr or "")
    if "does not depend on any axioms" in out:
        return []
    if _AXIOM_LINE.search(out):
        return parse_axioms(out)
    return None  # unknown identifier, build failure, or no definitive output


def validate_batch(candidates: List[Candidate], lean_root: Path, timeout: int = 600) -> List[Verdict]:
    """Validate many candidates with ONE `lake build`, ruling per candidate.

    Lake parallelizes module builds internally, so a single build over all
    candidate targets is safe and faster than one process each. Per-candidate
    success is attributed by *queryability* (is ``Cand.candidate`` printable
    after building?), never by guessing from the shared error log — so lake's
    fail-fast behavior cannot cause a false "pass".
    """
    if not candidates:
        return []
    search_dir = lean_root / "Search"
    search_dir.mkdir(exist_ok=True)
    mods = {c.id: _module_name(c) for c in candidates}
    for c in candidates:
        (search_dir / f"{mods[c.id]}.lean").write_text(c.source, encoding="utf-8")
    targets = [f"Search.{mods[c.id]}" for c in candidates]

    build = subprocess.run(
        ["lake", "build", *targets],
        cwd=lean_root, capture_output=True, text=True, timeout=timeout,
    )
    all_errors = parse_build_errors((build.stdout or "") + "\n" + (build.stderr or ""))

    verdicts: List[Verdict] = []
    for c in candidates:
        mod = mods[c.id]
        target = f"Search.{mod}"
        cand_ax = _print_axioms(lean_root, target, CANDIDATE_THM, timeout)
        compiles = cand_ax is not None
        axioms: List[str] = []
        implies_original = False
        axioms_clean = False
        if compiles:
            obl_ax = _print_axioms(lean_root, target, OBLIGATION_THM, timeout)
            implies_original = obl_ax is not None
            axioms = sorted(set(cand_ax) | set(obl_ax or []))
            axioms_clean = axioms_are_clean(axioms)
        errors = [e for e in all_errors if f"{mod}.lean" in e]
        if not compiles and not errors:
            errors = ["candidate module did not build (see batch log)"]
        verdicts.append(Verdict(
            candidate_id=c.id,
            compiles=compiles,
            axioms_clean=axioms_clean,
            implies_original=implies_original,
            axioms=axioms,
            errors=errors,
        ))
    return verdicts


def validate(candidate: Candidate, lean_root: Path, timeout: int = 300) -> Verdict:
    """Compile a single candidate and rule on it (thin wrapper over the batch path)."""
    return validate_batch([candidate], lean_root, timeout=timeout)[0]


def compiles_clean(source: str, decl_full_name: str, lean_root: Path, timeout: int = 300) -> bool:
    """True iff `source` builds AND `decl_full_name` depends only on clean axioms.

    A general helper (used by the strictness check): write a scratch module,
    build it, and confirm the named declaration is queryable with clean axioms.
    """
    search_dir = lean_root / "Search"
    search_dir.mkdir(exist_ok=True)
    mod = "_CompilesClean"
    (search_dir / f"{mod}.lean").write_text(source, encoding="utf-8")
    target = f"Search.{mod}"
    subprocess.run(["lake", "build", target], cwd=lean_root,
                   capture_output=True, text=True, timeout=timeout)
    ax = _print_axioms(lean_root, target, decl_full_name, timeout)
    (search_dir / f"{mod}.lean").unlink(missing_ok=True)
    return ax is not None and axioms_are_clean(ax)


def clean_search_dir(lean_root: Path) -> None:
    """Remove generated candidate/query files (keeps .gitkeep)."""
    search_dir = lean_root / "Search"
    if not search_dir.exists():
        return
    for f in search_dir.glob("*.lean"):
        f.unlink(missing_ok=True)


def main(argv: List[str]) -> int:
    ap = argparse.ArgumentParser(description="Validate Lean proof-search candidates (ground-truth oracle).")
    ap.add_argument("candidates", help="JSONL of Candidate records")
    ap.add_argument("-o", "--out", required=True, help="JSONL of Verdict records to write")
    ap.add_argument("--lean-root", default="lean4-proofs", help="Path to the Lake project root")
    ap.add_argument("--clean", action="store_true", help="Remove scratch candidates after validating")
    args = ap.parse_args(argv)

    lean_root = Path(args.lean_root).resolve()
    candidates = []
    with open(args.candidates, encoding="utf-8") as fh:
        for line in fh:
            line = line.strip()
            if line:
                candidates.append(Candidate.from_dict(json.loads(line)))
    verdicts = validate_batch(candidates, lean_root)
    with open(args.out, "w", encoding="utf-8") as fh:
        for v in verdicts:
            fh.write(json.dumps(v.to_dict(), ensure_ascii=False) + "\n")
    if args.clean:
        clean_search_dir(lean_root)
    accepted = sum(1 for v in verdicts if v.accepted)
    print(f"validated {len(verdicts)} candidate(s): {accepted} accepted", file=sys.stderr)
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
