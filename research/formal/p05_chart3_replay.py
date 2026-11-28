"""Replay the bounded original p0_5 chart-3 proof on one Lean worker."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import time

HERE = Path(__file__).resolve().parent
DEFAULT = [
    ".p05-chart2", ".p05-chart2/release", ".wide-canonical", ".branch-intersections/olean",
    ".p05-upper/charts", ".p05-upper", ".dead-options", ".trivial-positive/p0",
    ".trivial-positive", ".trivial-search", ".trivial-prefix", ".bit-rup-work",
    ".finite-positive", ".finite-new", ".one-release", ".checked",
]


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--output", type=Path, default=HERE / ".p05-chart3")
    ap.add_argument("--dependency", type=Path, action="append", default=[])
    ap.add_argument("--lean", default="lean")
    args = ap.parse_args()
    lean = shutil.which(args.lean)
    if not lean or "version 4.24.0," not in subprocess.check_output([lean, "--version"], text=True):
        ap.error("Use the pinned Lean 4.24.0 toolchain.")
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=True)
    deps = [out, *args.dependency, *(HERE / p for p in DEFAULT), *sorted(HERE.glob(".lake/packages/*/.lake/build/lib/lean"))]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(str(p.resolve()) for p in deps))
    for m in ["P05Chart3Cut", "P05Chart3Reduction", "P05Chart3Bounds"]:
        process = subprocess.Popen([lean, "-j1", "-M480", "-s4096", "--root=.", "-o",
                                    str(out / (m+".olean")), m+".lean"], cwd=HERE, env=env)
        peak = 0
        status = Path(f"/proc/{process.pid}/status")
        while process.poll() is None:
            try:
                kib = next(int(line.split()[1]) for line in status.read_text().splitlines() if line.startswith("RssAnon:"))
            except (FileNotFoundError, StopIteration):
                pass
            else:
                peak = max(peak,kib)
                if peak>700*1024:
                    process.kill()
                    process.wait()
                    raise RuntimeError(f"{m} exceeded 700 MiB anonymous memory")
            time.sleep(0.10)
        if process.returncode:
            raise subprocess.CalledProcessError(process.returncode,m)
        print(f"checked {m}, peak {peak} KiB anonymous",flush=True)


if __name__ == "__main__":
    main()
