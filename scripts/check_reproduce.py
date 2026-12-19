"""Run every command in REPRODUCE.md, so the instructions cannot rot.

Only fenced blocks marked `sh` run. A command that takes too long for CI goes
in a block marked `text`, which this script ignores. The script runs each line
of each `sh` block, in file order, from the top of the repository, with
`bash -e`. It stops at the first failure and names the section and the line.
It also fails when the `##` headings differ from the list the book points to.

    python -m scripts.check_reproduce [REPRODUCE.md]
"""
from __future__ import annotations

import re
import subprocess
import sys
from dataclasses import dataclass
from pathlib import Path
from typing import List, Sequence

ROOT = Path(__file__).resolve().parents[1]

# The book links to these headings, so the list is a contract.
REQUIRED_SECTIONS = [
    "Chapter 1", "Chapter 2", "Chapter 6", "Chapter 8", "Chapter 9",
    "Chapter 11", "Chapter 12", "Chapter 16", "Chapter 18", "Appendix B",
]

_FENCE = re.compile(r"^```(\S*)\s*$")
_HEADING = re.compile(r"^## (.+?)\s*$")


@dataclass(frozen=True)
class Command:
    section: str
    line: str


def _walk(text: str):
    """Yield (section, fence_language, line) for every line outside the fence markers."""
    section, lang = "", None
    for raw in text.splitlines():
        fence = _FENCE.match(raw)
        if fence:
            lang = fence.group(1) if lang is None else None
            continue
        if lang is None:
            heading = _HEADING.match(raw)
            if heading:
                section = heading.group(1)
        yield section, lang, raw


def headings(text: str) -> List[str]:
    """The `##` headings, ignoring any inside a code fence."""
    return [section for section, lang, raw in _walk(text)
            if lang is None and _HEADING.match(raw)]


def commands(text: str) -> List[Command]:
    """Every non-blank, non-comment line in an `sh` block, in order."""
    found = []
    for section, lang, raw in _walk(text):
        line = raw.strip()
        if lang == "sh" and line and not line.startswith("#"):
            found.append(Command(section, line))
    return found


def heading_problems(found: Sequence[str]) -> List[str]:
    problems = []
    for name in REQUIRED_SECTIONS:
        if name not in found:
            problems.append(f"missing section: {name}")
    for name in found:
        if name not in REQUIRED_SECTIONS:
            problems.append(f"unexpected section: {name}")
    if not problems and list(found) != REQUIRED_SECTIONS:
        problems.append("sections are out of order")
    if len(set(found)) != len(found):
        problems.append("a section heading appears twice")
    return problems


def run(path: Path, cwd: Path = ROOT) -> int:
    text = path.read_text()
    problems = heading_problems(headings(text))
    if problems:
        print("\n".join(f"{path.name}: {p}" for p in problems), file=sys.stderr)
        return 1
    todo = commands(text)
    if not todo:
        print(f"{path.name}: no sh commands found", file=sys.stderr)
        return 1
    for n, cmd in enumerate(todo, 1):
        print(f"[{n}/{len(todo)}] {cmd.section}: {cmd.line}", flush=True)
        result = subprocess.run(["bash", "-e", "-c", cmd.line], cwd=cwd)
        if result.returncode != 0:
            print(f"FAILED in section '{cmd.section}' (exit {result.returncode}): {cmd.line}",
                  file=sys.stderr)
            return 1
    print(f"all {len(todo)} commands in {path.name} passed")
    return 0


def main(argv: Sequence[str] | None = None) -> int:
    args = list(sys.argv[1:] if argv is None else argv)
    path = Path(args[0]) if args else ROOT / "REPRODUCE.md"
    if not path.is_file():
        print(f"no such file: {path}", file=sys.stderr)
        return 2
    return run(path)


if __name__ == "__main__":
    raise SystemExit(main())
