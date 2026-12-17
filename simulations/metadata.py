"""
Task 8.5 — Reproducibility metadata writer.

Every simulation run writes a JSON metadata file alongside its output
capturing: git commit hash, input file hashes, seed, parameters,
iteration count, timestamp, and library versions.
"""
import hashlib
import json
import subprocess
import sys
import time
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Any


def _git_hash() -> str:
    try:
        result = subprocess.run(
            ["git", "rev-parse", "HEAD"],
            capture_output=True, text=True, check=True,
        )
        return result.stdout.strip()
    except Exception:
        return "unknown"


def _sha256(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def _lib_versions() -> dict:
    libs = {}
    for lib in ("numpy", "scipy", "matplotlib", "networkx"):
        try:
            mod = __import__(lib)
            libs[lib] = getattr(mod, "__version__", "unknown")
        except ImportError:
            libs[lib] = "not installed"
    libs["python"] = sys.version
    return libs


@dataclass
class SimulationMetadata:
    simulation_name: str
    timestamp_utc: str
    git_commit: str
    seed: int
    n_iter: int
    parameters: dict
    input_files: dict     # {label: {"path": str, "sha256": str}}
    library_versions: dict = field(default_factory=_lib_versions)
    notes: str = ""

    def write(self, output_dir: Path) -> Path:
        output_dir.mkdir(parents=True, exist_ok=True)
        safe_name = self.simulation_name.replace(" ", "_").replace("/", "_")
        path = output_dir / f"metadata_{safe_name}.json"
        with path.open("w") as f:
            json.dump(asdict(self), f, indent=2)
        return path


def make_metadata(
    simulation_name: str,
    seed: int,
    n_iter: int,
    parameters: dict,
    input_paths: list,   # list of Path objects to hash
    notes: str = "",
) -> SimulationMetadata:
    input_files = {}
    for p in input_paths:
        p = Path(p)
        if p.exists():
            input_files[p.name] = {"path": str(p), "sha256": _sha256(p)}
        else:
            input_files[p.name] = {"path": str(p), "sha256": "file not found"}

    return SimulationMetadata(
        simulation_name=simulation_name,
        timestamp_utc=time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        git_commit=_git_hash(),
        seed=seed,
        n_iter=n_iter,
        parameters=parameters,
        input_files=input_files,
        library_versions=_lib_versions(),
        notes=notes,
    )
