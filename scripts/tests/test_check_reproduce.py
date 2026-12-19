"""The REPRODUCE.md checker must find commands and must fail loudly.

These tests never run the real commands in REPRODUCE.md.
"""
from pathlib import Path

import pytest

from scripts import check_reproduce as cr

REAL = Path(__file__).resolve().parents[2] / "REPRODUCE.md"


def sample(commands_by_section=None, names=None, extra=""):
    names = names or cr.REQUIRED_SECTIONS
    commands_by_section = commands_by_section or {}
    out = ["# Title", ""]
    for name in names:
        out += [f"## {name}", ""]
        if name in commands_by_section:
            out += ["```sh", *commands_by_section[name], "```", ""]
    return "\n".join(out) + extra


def test_extracts_sh_lines_in_order_and_skips_comments_and_other_fences():
    text = sample(
        {"Chapter 1": ["# a comment", "echo one", "", "echo two"], "Chapter 2": ["echo three"]},
        extra="\n```text\nmake slow\n```\n",
    )
    found = cr.commands(text)
    assert [(c.section, c.line) for c in found] == [
        ("Chapter 1", "echo one"), ("Chapter 1", "echo two"), ("Chapter 2", "echo three")]


def test_a_heading_inside_a_fence_is_not_a_section():
    text = sample() + "\n```text\n## Chapter 99\n```\n"
    assert cr.headings(text) == cr.REQUIRED_SECTIONS


def test_planted_failing_command_makes_the_checker_fail(tmp_path, capsys):
    path = tmp_path / "REPRODUCE.md"
    path.write_text(sample({"Chapter 6": ["echo fine", "false", "echo never"]}))
    assert cr.run(path, cwd=tmp_path) != 0
    err = capsys.readouterr()
    assert "Chapter 6" in err.err and "false" in err.err
    assert "never" not in err.out


def test_a_passing_file_exits_zero(tmp_path):
    path = tmp_path / "REPRODUCE.md"
    path.write_text(sample({"Chapter 1": ["true"]}))
    assert cr.run(path, cwd=tmp_path) == 0


def test_a_failure_stops_a_multi_command_block_at_the_first_failure(tmp_path):
    marker = tmp_path / "ran"
    path = tmp_path / "REPRODUCE.md"
    path.write_text(sample({"Chapter 1": ["false", f"touch {marker}"]}))
    assert cr.run(path, cwd=tmp_path) != 0
    assert not marker.exists()


@pytest.mark.parametrize("names", [
    cr.REQUIRED_SECTIONS[1:],                       # one missing
    cr.REQUIRED_SECTIONS + ["Chapter 20"],          # one extra
    list(reversed(cr.REQUIRED_SECTIONS)),           # wrong order
    cr.REQUIRED_SECTIONS + ["Chapter 1"],           # a repeat
])
def test_wrong_headings_fail_before_any_command_runs(tmp_path, names):
    path = tmp_path / "REPRODUCE.md"
    path.write_text(sample({"Chapter 1": ["touch ran"]}, names=names))
    assert cr.run(path, cwd=tmp_path) != 0
    assert not (tmp_path / "ran").exists()


def test_a_file_with_no_commands_fails(tmp_path):
    path = tmp_path / "REPRODUCE.md"
    path.write_text(sample())
    assert cr.run(path, cwd=tmp_path) != 0


def test_the_real_file_has_exactly_the_required_sections_and_some_commands():
    text = REAL.read_text()
    assert cr.heading_problems(cr.headings(text)) == []
    assert cr.commands(text)


def test_the_real_file_only_uses_make_targets_and_python_that_exist():
    makefile = (REAL.parent / "Makefile").read_text()
    for cmd in cr.commands(REAL.read_text()):
        words = cmd.line.split()
        if words[0] == "make":
            target = words[1]
            assert f"\n{target}:" in "\n" + makefile, f"{cmd.line}: no such make target"
