"""Replay both unrestricted p0_5 chart-2 branch certificates and join them.

After building the documented upstream repositories, run
    python -B p05_chart2_checkpoint.py
    python -B p05_chart2_whole.py
The complete arithmetic replays take hours on a single worker. The root is
reported only after the kernel accepts it. Re-running validates and resumes
each completed page. Only private scratch files are written.
"""
import argparse
import hashlib
import os
from pathlib import Path
import subprocess
import sys
from p05_chart2_zeros import HERE,WORK,lean_env

RAW={"right":"50d1bd21697e37a704f87c17e19ef78fdf6de289c0d69a1449e4b49694f368d9",
     "left":"71a9670db9729468b21886625a5480a5b839b6d913363ca3370a2596d0514765"}
SMALL={"right":"169b66c20b4556479900369f51624531b3c72d33f2fd54858ea3e805f68b6e56",
       "left":"02b952d52b1b817b3aef106fa7e02d5ba7bf675fc67b0352334f7fdc7f8537a7"}

def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest() if p.is_file() else None

def script(name,*args):
    subprocess.run([sys.executable,"-B",str(HERE/(name+".py")),*map(str,args)],cwd=HERE,check=True)

def small(side,out):
    small=out/(f"p05_chart2_{side}_short.gdg.xz")
    if digest(small)==SMALL[side]:return small
    raw=HERE/(f"p05_chart2_{side}.gdg.xz")
    if not raw.is_file():
        raw=out/raw.name
        if digest(raw)!=RAW[side]:
            chart=51 if side=="right" else 50
            script("p05_chart2_large",chart,"--output",out)
            script("p05_chart2_pack",raw,out/f"chart2x{chart}.declarations.lean.xz","--test-rejections")
    if digest(raw)!=RAW[side]:raise ValueError("source geometric DAG checksum mismatch")
    script("p05_chart2_minimize",raw,small,"--reorder","--alternate")
    if digest(small)!=SMALL[side]:raise ValueError("minimization output differs")
    return small

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument("--work",type=Path,default=WORK)
    ap.add_argument("--branch",choices=["left","right","both"],default="both")
    ap.add_argument("--join-only",action="store_true")
    ap.add_argument("--dependency",type=Path,action="append",default=[])
    a=ap.parse_args();w=a.work.resolve();out=w/"candidates";out.mkdir(exist_ok=True,parents=True)
    if a.join_only and a.branch!="both":ap.error("--join-only needs both branches")
    dirs=[w/("full-"+s) for s in ("right","left")]
    if not a.join_only:
        for side in (("right","left") if a.branch=="both" else (a.branch,)):
            packet=small(side,out)
            param=[v for p in a.dependency for v in ("--dependency",p)]
            script("p05_chart2_dag",w/("full-"+side),"P05Chart2"+side.title(),packet,
                   "--arith","--fuse","--page",1024,"--batch",32,
                   "--segment",("8:256" if side=="right" else "4:256"),
                   "--indexed-from",(12 if side=="right" else 4),"--build","--resume",*param)
    if a.branch!="both":return
    for side,d in zip(("right","left"),dirs):
        if not (d/("P05Chart2"+side.title()+".olean")).is_file():
            raise ValueError("missing whole arithmetic root: "+side)
    upstream=[w/"release",w,*a.dependency,HERE/".branch-intersections/olean",HERE/".trivial-positive/p0",
              HERE/".trivial-positive"]
    env=lean_env();env["LEAN_PATH"]=os.pathsep.join(map(str,dirs+upstream))+os.pathsep+env["LEAN_PATH"]
    lean=HERE.parent/"lean-4.24.0-linux/bin/lean"
    command=[str(lean),"-j1","-M680","-s49152","--root=.","-o",str(w/"P05Chart2Unrestricted.olean"),
             "P05Chart2Unrestricted.lean"]
    subprocess.run(command,cwd=HERE,env=env,check=True)
    print("kernel checked both quantitative upper bounds and the unrestricted count 378")
if __name__=="__main__":main()
