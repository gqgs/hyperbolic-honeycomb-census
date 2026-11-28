"""Check the two exact geometric archive cardinalities and their exhaustion criteria."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess

from archive_ambient_release import check_module

THEOREMS = {
    "NamedOrientedFiber": ["properAbove_card", "embed_proper"],
    "ArchiveOrientedModels": ["model_sense", "proper_count_of_distinct"],
    "ArchiveProperLower": ["named_proper_card", "proper_lower"],
    "ArchiveCensusReduction": ["named_full_card", "full_iff", "proper_iff", "covers_iff_recovery_and_archive"],
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True)
    parser.add_argument("--ambient", type=Path, required=True,
                        help="completed archive_ambient_release.py work directory")
    parser.add_argument("--orientation", type=Path, required=True,
                        help="completed archive_orientation_release.py output")
    parser.add_argument("--dependency", type=Path, action="append", default=[])
    args = parser.parse_args()
    out, ambient, sense = (p.resolve() for p in [args.work, args.ambient, args.orientation])
    for path in [ambient / "ArchiveAmbientLower.olean", sense / "ArchiveOrientationRecord.olean"]:
        if not path.is_file():
            parser.error(f"missing upstream theorem {path}")
    lean = os.environ.get("LEAN") or shutil.which("lean")
    if not lean or "version 4.24.0," not in subprocess.check_output([lean, "--version"], text=True):
        parser.error("the pinned Lean 4.24.0 toolchain is required")
    out.mkdir(parents=True, exist_ok=True)
    deps = [ambient, ambient / "arithmetic", ambient / "static", sense,
            *(p.resolve() for p in args.dependency),
            *(Path(p) for p in os.getenv("LEAN_PATH", "").split(os.pathsep) if p)]
    for module, roots in THEOREMS.items():
        check_module(module, out, deps, lean, False)
        log = (out / (module + ".log")).read_text()
        reported = {decl.split(".")[-1] for decl in
                    re.findall(r"'([^']+)' depends on axioms:", log)}
        if not set(roots) <= reported:
            raise RuntimeError(f"missing theorem report in {module}: {set(roots) - reported}")
        print(log.strip(), flush=True)


if __name__ == "__main__":
    main()
