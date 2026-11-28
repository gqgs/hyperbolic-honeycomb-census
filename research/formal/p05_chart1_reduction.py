"""Recheck the exact unrestricted p0_5 chart-1 decomposition on pinned Lean 4.24.0.

The small zero certificate uses original polygon, row and clash clauses. Rebuilding
the two chart-2 roots is only an import prerequisite of the shared input adapter.
"""
import argparse
from hashlib import sha256
import json
import lzma
import os
from pathlib import Path
import subprocess
import time

from p05_c3_rup import emit
from p05_chart2_zeros import HERE, lean_env

PACKET_SHA = "44033499c8a2553055b78e53d19fd364631a39a532f651a5d2251607c7c5c77f"


def environment(out):
    env = lean_env()
    paths = [out, out / "exclusion", *[HERE / name for name in
        (".p05-chart3", ".p05-c3-rup", ".p05-chart2/full-left", ".p05-chart2/full-right",
         ".p05-chart2/release", ".branch-intersections/olean", ".trivial-positive/p0",
         ".trivial-positive", ".wide-canonical", ".p25-scope")]]
    env["LEAN_PATH"] = os.pathsep.join(str(d) for d in paths) + os.pathsep + env["LEAN_PATH"]
    return env


def checked(lean, cwd, module, dest, env):
    proc = subprocess.Popen([str(lean), "-j1", "-M680", "-s24576", "--root=.", "-o",
                             str(dest / (module+".olean")), module+".lean"], cwd=cwd, env=env)
    peak = 0
    try:
        while proc.poll() is None:
            try:
                stat = Path(f"/proc/{proc.pid}/status").read_text()
                peak = max(peak,next(int(s.split()[1]) for s in stat.splitlines() if s.startswith("RssAnon:")))
            except (FileNotFoundError, StopIteration, ProcessLookupError):
                pass
            if peak > 768*1024:
                proc.kill()
                raise MemoryError(f"{module} exceeds the 768 MiB anonymous-memory guard")
            time.sleep(0.08)
    finally:
        proc.wait()
    if proc.returncode:
        raise subprocess.CalledProcessError(proc.returncode, module)
    print(f"checked {module}, peak RssAnon {peak} KiB",flush=True)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output",type=Path,default=HERE / ".p05-chart1")
    parser.add_argument("--lean",type=Path,default=HERE.parent / "lean-4.24.0-linux/bin/lean")
    args=parser.parse_args()
    out=args.output.resolve()
    out.mkdir(exist_ok=True,parents=True)
    lean=args.lean.resolve()
    if "version 4.24.0," not in subprocess.check_output([str(lean),"--version"],text=True):
        parser.error("the pinned Lean 4.24.0 toolchain is required")
    packet=(HERE/"p05_chart1_exclusion.json.xz").read_bytes()
    if sha256(packet).hexdigest()!=PACKET_SHA: raise ValueError("incorrect exclusion packet")
    doc=json.loads(lzma.decompress(packet))
    modules=emit(out/"exclusion","P05Chart1Exclusion",doc)
    env=environment(out)
    for m in modules: checked(lean,out/"exclusion",m,out/"exclusion",env)
    for m in ["P05Chart1Cases","P05Chart1Reduction"]: checked(lean,HERE,m,out,env)


if __name__=="__main__": main()
