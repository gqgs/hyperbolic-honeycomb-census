"""Kernel-check the p0_5 closure rules and concrete twelve-completion theorem.

The default builds every repository import from source, using only the pinned
Lean 4.24.0 distribution. Use repeated --prebuilt DIR to reuse prior checked
upstream modules. Sources owned by this checkpoint are always rebuilt.
"""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess

HERE=Path(__file__).resolve().parent


def main():
    p=argparse.ArgumentParser(description=__doc__)
    local=HERE.parent/"lean-4.24.0-linux/bin/lean"
    p.add_argument("--lean",type=Path,default=local if local.exists() else Path(shutil.which("lean") or "lean"))
    p.add_argument("--work",type=Path,default=HERE/".p05-upper/release")
    p.add_argument("--prebuilt",type=Path,action="append",default=[])
    a=p.parse_args();work=a.work.resolve();work.mkdir(exist_ok=True,parents=True)
    if "version 4.24.0" not in subprocess.check_output([str(a.lean),"--version"],text=True):
        raise ValueError("the checkpoint pins Lean 4.24.0")
    deps=[d.resolve() for d in a.prebuilt]
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[work]+deps)))
    done=set()
    def visit(m):
        if m in done:return
        path=HERE/(m.replace(".","/")+".lean")
        if not path.is_file():return
        done.add(m)
        for dep in re.findall(r"^import\s+([^\s/]+)",path.read_text(),re.M):visit(dep)
        rel=Path(m.replace(".","/")+".olean")
        if not m.startswith("P05Upper") and any((d/rel).exists() for d in deps):return
        out=work/rel;out.parent.mkdir(exist_ok=True,parents=True)
        print("checking",m,flush=True)
        subprocess.run([str(a.lean),"-j1","-M760","-s49152","--root=.","-o",str(out),str(path)],
                       cwd=HERE,env=env,check=True)
    visit("P05UpperRowSample")


if __name__=="__main__":main()
