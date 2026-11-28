"""Rebuild the reusable p0_5 pruning results, including both whole one-option counts.

Default compilation uses local Lean sources and Lean 4.24.0, one worker.
--prebuilt DIR may be repeated to reuse existing upstream builds.
"""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from time import monotonic

HERE=Path(__file__).resolve().parent


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--work",type=Path,default=HERE/".p05-upper/cached-release")
    p.add_argument("--prebuilt",type=Path,action="append",default=[])
    local=HERE.parent/"lean-4.24.0-linux/bin/lean"
    p.add_argument("--lean",type=Path,default=local if local.exists() else Path(shutil.which("lean") or "lean"))
    args=p.parse_args();work=args.work.resolve();work.mkdir(exist_ok=True,parents=True)
    deps=[d.resolve() for d in args.prebuilt]
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[work]+deps)))
    if "version 4.24.0" not in subprocess.check_output([str(args.lean),"--version"],text=True):
        raise ValueError("use Lean 4.24.0")
    done=set()
    def check(m):
        if m in done:return
        src=HERE/(m.replace(".","/")+".lean")
        if not src.exists():return
        done.add(m)
        for dep in re.findall(r"^import\s+([^\s/]+)",src.read_text(),re.M):check(dep)
        rel=Path(m.replace(".","/")+".olean")
        if not m.startswith("P05Upper") and any((d/rel).exists() for d in deps):return
        out=work/rel;out.parent.mkdir(exist_ok=True,parents=True)
        start=monotonic()
        subprocess.run([str(args.lean),"-j1","-M760","-s49152","--root=.","-o",str(out),str(src)],
                       cwd=HERE,env=env,check=True)
        print(m,round(monotonic()-start,1),"seconds",flush=True)
    check("P05UpperHotCores")
    flags=["--dependency",str(work)]
    for d in deps:flags+=["--dependency",str(d)]
    subprocess.run([sys.executable,"-B",str(HERE/"p05_upper_seed_proof.py"),"9","33","--lean",
                    str(args.lean),"--work",str(work/"charts"),*flags],cwd=HERE,check=True)


if __name__=="__main__":main()
