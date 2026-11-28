"""Regenerate the private geometry-to-original-selector proof and check its source closure."""
import argparse
import hashlib
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path, help="dedicated scratch directory")
    parser.add_argument("--emit-only", action="store_true")
    parser.add_argument("--lean", default="lean", help="pinned Lean 4.24.0 executable")
    parser.add_argument("--module", action="append", help="check a particular checkpoint instead of the whole converse")
    parser.add_argument("--build-dir", type=Path, help="reuse a source-verified build directory")
    args = parser.parse_args()
    work = args.work.resolve()
    out = work / "generated"
    if work == HERE or HERE.is_relative_to(work):
        parser.error("choose a separate scratch directory")
    out.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1")

    def run(script, *options):
        subprocess.run([sys.executable, "-B", str(HERE / script), *map(str, options)],
                       cwd=HERE, env=env, check=True)

    run("../local_fan_trace.py", "--lean-dir", out)
    run("local_fan_replay.py", "--work", out, "--emit-only")
    run("../local_fan_metric.py", "--work", out, "--emit-only")
    run("local_fan_archive.py", "--work", out)
    run("local_link_tables.py", out)
    run("local_link_symmetry.py", out, "--rows-dir", out)
    run("local_quotient.py", "--work", out, "--sym-data", out / "LocalLinkSymData.lean")
    run("physical_chart_tables.py", out)
    run("physical_chart_options.py", out, "--quotient-data", out)
    run("original_chart_layout.py", out)
    sources = sorted(out.glob("*.lean"))
    digest = hashlib.sha256()
    for path in sources:
        digest.update(path.name.encode() + b"\0" + hashlib.sha256(path.read_bytes()).digest())
    expected = "494e48f8e4eab683689761f6834878c1db6dcb92d5805ba4b1aed91475250492"
    if len(sources) != 1231 or digest.hexdigest() != expected:
        raise SystemExit(f"Unexpected generated source set in {out}: {len(sources)} files, {digest.hexdigest()}")
    print(f"{len(sources)} exact Lean sources: {expected}", flush=True)
    if args.emit_only:
        return
    roots = args.module or ["GeometricSuppliedConverse"]
    run("gallery_checkpoint.py", "--lean", args.lean, "--generated", out,
        "--build-dir", args.build_dir or (work / "checked"), *roots)


if __name__ == "__main__":
    main()
