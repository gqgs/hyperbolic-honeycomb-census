"""Rebuild the 144-option Lean checkpoint serially from the local source closure.

From formal/ in the private checkout:
  python dead_options_replay.py
  python dead_options_packet.py              # separate external 245-option proof

The Lean command requires Lean 4.24.0. All local source imports are recursively
built into a new directory, including the selector tables and both semantic
bridges. Neither the SAT solver nor the search output is required by this build.
Use --work to select another output directory. --sources prints the source closure.
"""
import argparse
from hashlib import sha256
from pathlib import Path
import os
import re
import shutil
import subprocess

HERE=Path(__file__).resolve().parent
TARGET="DeadOptionsCheckpoint"


def order(target):
    seen=set()
    out=[]
    def visit(m):
        if m in seen:return
        seen.add(m)
        path=HERE/(m.replace(".","/")+".lean")
        if not path.is_file():return
        for dep in re.findall(r"^import\s+([^\s/]+)",path.read_text(),re.M):
            visit(dep)
        out.append((m,path))
    visit(target)
    return out


def main():
    p=argparse.ArgumentParser(description=__doc__)
    local=HERE.parent/"lean-4.24.0-linux/bin/lean"
    p.add_argument("--lean",type=Path,default=local if local.exists() else Path(shutil.which("lean") or "lean"))
    p.add_argument("--work",type=Path,default=HERE/".dead-options/release")
    p.add_argument("--sources",action="store_true")
    p.add_argument("--prebuilt",action="append",type=Path,default=[],
                   help="reuse already checked transitive dependencies from this path; default rebuilds everything")
    a=p.parse_args()
    modules=order(TARGET)
    if a.sources:
        for _,f in modules:print(sha256(f.read_bytes()).hexdigest(),f.relative_to(HERE))
        return
    version=subprocess.check_output([str(a.lean),"--version"],text=True)
    if "version 4.24.0" not in version:raise RuntimeError(version)
    work=a.work.resolve();work.mkdir(parents=True,exist_ok=True)
    search=[str(work)]+[str(x.resolve()) for x in a.prebuilt]
    if os.environ.get("LEAN_PATH"):search.append(os.environ["LEAN_PATH"])
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(search))
    for name,path in modules:
        out=Path(name.replace(".","/")+".olean")
        if not name.startswith("DeadOptions") and any((x/out).is_file() for x in a.prebuilt):
            continue
        dest=work/out;dest.parent.mkdir(parents=True,exist_ok=True)
        print("checking",name,flush=True)
        subprocess.run([str(a.lean),"-j1","-M720","-s49152","--root=.","-o",
                        str(dest),str(path)],cwd=HERE,env=env,check=True)


if __name__=="__main__":main()
