"""Join the sparse upper, checked signed-clause bank and original positive archive.

Run in the proof directory after building the input packages. --stage bank
needs only the sparse checker base, bank selectors and original positives.
"""
import argparse
import os
from pathlib import Path
import shutil

from coverage_columns_release import compile_modules

HERE = Path(__file__).resolve().parent
BASE = [
    ".p25-sparse/proofs", ".p25-sparse/olean", ".p25-topology/olean", ".p25-scope", ".p25-seed-sym/olean",
    ".wide-canonical", ".wide-p2", ".typed-rup", ".short-rup", ".p25-bind-slim/olean",
    ".p25-slim", ".p25-bind-full", ".p25-bind", ".p25-forest-fast",
    ".shared-steps/olean", ".shared-bank/olean", ".shared-rup/olean",
    ".upper-original-25", ".bit-rup-work/lane/source-clean/olean",
    ".trivial-search", ".trivial-prefix", ".bit-rup-work", ".finite-positive",
    ".checked", ".one-release", ".one-work", ".trivial-positive/p2",
    ".trivial-positive/p0", ".trivial-positive/p1", ".trivial-positive/clean/kernel",
    ".trivial-positive/clean/joins", ".trivial-positive", ".coverage-columns/build",
    ".archive-cover", ".archive-positive", ".archive-edge", ".anchor-result",
    ".anchor-fast", ".anchor-static", ".anchor-packet",
]
BANK = ["P25SparseSigned", "P25SparseListing", "P25SparseBankSigned"]


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("output", type=Path)
    p.add_argument("--stage", choices=("bank", "conditional", "all"), default="all")
    p.add_argument("--lean", default="lean")
    p.add_argument("--prebuilt", type=Path, action="append", default=[],
                   help="Additional existing sparse-root, graft, or geometry object directory")
    p.add_argument("--resume", action="store_true")
    p.add_argument("--geometry-rss-kib", type=int, default=5100000,
                   help="isolated terminal wrapper import ceiling; one Lean process")
    args = p.parse_args()
    out = args.output.resolve()
    if out == HERE:
        p.error("use a separate output directory")
    out.mkdir(parents=True, exist_ok=True)
    targets = BANK.copy()
    if args.stage != "bank":
        targets.append("P25ArchiveUpper")
    if args.stage == "all":
        targets.extend(["P25SparseConsequences", "P25SparseOriginal", "P25SparseOriginalGeometry"])
    for module in targets:
        filename = module + ".lean"
        shutil.copyfile(HERE / filename, out / filename)
    paths = [*args.prebuilt, *(HERE / r for r in BASE)]
    mathlib = [str(d.resolve()) for d in (HERE / ".lake/packages").glob("*/.lake/build/lib/lean")]
    os.environ["LEAN_PATH"] = os.pathsep.join([*mathlib, os.getenv("LEAN_PATH", "")])
    binary = Path(shutil.which(args.lean) or args.lean).resolve()
    compile_modules(out, targets, binary, paths, 2800000, args.geometry_rss_kib, args.resume)
