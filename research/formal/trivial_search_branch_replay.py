"""Replay the intersection counts using a prebuilt original positive-column bank."""
import argparse
import os
from pathlib import Path

from trivial_search_global_dag import run

ROOT = Path(__file__).resolve().parent
BASE = [
    "trivial_search_branch_lower", "trivial_search_branch_values",
    "trivial_search_branch_positives",
]
SAMPLES = [
    "trivial_search_branch_exactsmall", "trivial_search_branch_exact32",
    "trivial_search_branch_exact80",
]


def replay(lean, output, prebuilt, stage):
    output = output.resolve()
    sources = output / "sources"
    objects = output / "olean"
    sources.mkdir(parents=True, exist_ok=True)
    paths = [Path(d) for d in os.environ.get("LEAN_PATH", "").split(os.pathsep) if d]
    paths = list(dict.fromkeys([*prebuilt, *paths]))

    def check(label, modules, mib):
        for module in modules:
            (sources / (module + ".lean")).write_bytes((ROOT / (module + ".lean")).read_bytes())
        plan = sources / (label + ".modules")
        plan.write_text("\n".join(modules) + "\n")
        run(lean, plan, objects, paths, len(modules) - 1, 1, 700 * 1024, ceiling=mib * 1024)

    check("intersection", BASE, 1024)
    if stage == "sample":
        check("sample", SAMPLES, 2048)
    if stage == "subtree":
        check("subtree", ["trivial_search_global_bound1464", "trivial_search_branch_lower1464"], 1024)
        check("subtree-exact", ["trivial_search_branch_exact1464"], 2048)
    if stage == "target":
        check("target", ["trivial_search_branch_exact16880"], 2048)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lean", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--prebuilt", action="append", type=Path, default=[])
    parser.add_argument("--stage", choices=["positive", "sample", "subtree", "target"], default="positive")
    args = parser.parse_args()
    replay(args.lean, args.output, args.prebuilt, args.stage)
