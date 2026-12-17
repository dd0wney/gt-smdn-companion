"""Shared data contracts for the Lean proof-search pipeline.

Mirrors the AI-smell/proofing convention: frozen dataclasses with
``to_dict``/``from_dict`` for JSONL I/O. The acceptance gate lives here as a
derived property so every consumer applies the same rule.
"""
from __future__ import annotations
from dataclasses import dataclass, asdict, field
from typing import List, Literal, Optional

# The only axioms a sound Mathlib proof may depend on. Anything else
# (notably ``sorryAx``, or a project-local ``axiom``) fails the soundness gate.
STANDARD_AXIOMS = ("propext", "Classical.choice", "Quot.sound")

# Structurally-sound strengthening kinds. Each guarantees the candidate is at
# least as strong as the original *by construction* (plan: non-vacuity gate):
#   drop-hyp   -- remove a hypothesis (strictly more general)
#   generalize -- widen a type/binder
#   tighten    -- strengthen the conclusion
CandidateKind = Literal["drop-hyp", "generalize", "tighten"]


@dataclass(frozen=True)
class Target:
    """A theorem we want to try to strengthen."""
    module: str            # e.g. "GTSMDN.Entropy"
    thm_name: str          # e.g. "max_dominates_avg"
    statement: str         # the binders + conclusion (no proof body)
    source_file: str       # repo-relative path to the .lean file
    original_source: str   # full original declaration incl. proof

    def to_dict(self) -> dict:
        return asdict(self)

    @staticmethod
    def from_dict(d: dict) -> "Target":
        return Target(**d)


@dataclass(frozen=True)
class Candidate:
    """A proposed strengthening, rendered as compilable Lean source.

    ``source`` is the full text of a scratch ``Search.*`` module: imports plus
    the renamed candidate theorem (and, when applicable, the ``T' -> T``
    obligation). It is immutable; mutable search state (elo, status) lives in
    the population layer, not here.
    """
    id: str
    target: str            # Target.thm_name this descends from
    kind: CandidateKind
    source: str
    parent: Optional[str]  # parent Candidate.id for evolutionary lineage

    def to_dict(self) -> dict:
        return asdict(self)

    @staticmethod
    def from_dict(d: dict) -> "Candidate":
        return Candidate(**d)


@dataclass(frozen=True)
class Verdict:
    """The Lean compiler's ground-truth ruling on a candidate."""
    candidate_id: str
    compiles: bool
    axioms_clean: bool       # #print axioms ⊆ STANDARD_AXIOMS
    implies_original: bool    # T' -> T obligation proven
    axioms: List[str] = field(default_factory=list)
    errors: List[str] = field(default_factory=list)
    # Advisory strictness signal (last field, so old JSONL loads via default):
    #   False = the reverse `original -> candidate` proved cleanly => equivalent,
    #           NOT a real strengthening (this is a proof, trustworthy);
    #   True  = the reverse did not prove => plausibly strictly stronger
    #           (heuristic — failure to prove is not a disproof);
    #   None  = not checked.
    strictly_stronger: Optional[bool] = None

    @property
    def accepted(self) -> bool:
        """All three machine-checkable gates must pass (human review is separate).

        Strictness is advisory and deliberately does NOT affect acceptance.
        """
        return self.compiles and self.axioms_clean and self.implies_original

    def to_dict(self) -> dict:
        return asdict(self)

    @staticmethod
    def from_dict(d: dict) -> "Verdict":
        return Verdict(**d)
