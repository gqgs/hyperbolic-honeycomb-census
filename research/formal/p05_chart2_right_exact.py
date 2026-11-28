"""Build the exact unrestricted right chart-2 fiber independently of the left."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
from p05_chart2_zeros import HERE, WORK, lean_env


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--work",type=Path,default=WORK)
    ap.add_argument("--dependency",action="append",type=Path,default=[])
    ap.add_argument("--join-only",action="store_true",help="reuse an already checked right-pair root")
    args=ap.parse_args()
    work=args.work.resolve()
    deps=[p.resolve() for p in args.dependency]
    if not args.join_only:
        options=[s for d in deps for s in ("--dependency",str(d))]
        subprocess.run([sys.executable,"-B",str(HERE/"p05_chart2_whole.py"),"--work",str(work),
                        "--branch","right",*options],cwd=HERE,check=True)
    right=work/"full-right"
    if not (right/"P05Chart2Right.olean").is_file():
        raise ValueError("the checked complete right-pair root is missing")
    env=lean_env()
    paths=[right,work/"release",work,*deps,HERE/".branch-intersections/olean",HERE/".trivial-positive/p0",
           HERE/".trivial-positive"]
    env["LEAN_PATH"]=os.pathsep.join(map(str,paths))+os.pathsep+env["LEAN_PATH"]
    lean=HERE.parent/"lean-4.24.0-linux/bin/lean"
    if "version 4.24.0," not in subprocess.check_output([str(lean),"--version"],text=True):
        raise ValueError("the release requires pinned Lean 4.24.0")
    subprocess.run([str(lean),"-j1","-M680","-s49152","--root=.","-o",str(work/"P05Chart2RightExact.olean"),
                    "P05Chart2RightExact.lean"],cwd=HERE,env=env,check=True)


if __name__=="__main__":
    main()
