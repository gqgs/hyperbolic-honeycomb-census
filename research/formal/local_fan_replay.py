"""Build the generated local fan proof with a bounded number of Lean processes."""
import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess

HERE = Path(__file__).resolve().parent

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--work", type=Path, required=True)
    ap.add_argument("--lean", default="lean")
    ap.add_argument("--group", type=int, default=12)
    ap.add_argument("--resume", action="store_true")
    ap.add_argument("--emit-only", action="store_true", help="write the combined sources for a separate kernel replay")
    args = ap.parse_args()
    if args.group < 1:
        raise ValueError("group must be positive")
    work = args.work.resolve()
    names = (work/"modules.txt").read_text().splitlines()
    lean = shutil.which(args.lean)
    if not args.emit_only and (lean is None or "version 4.24.0," not in subprocess.check_output([lean,"--version"],text=True)):
        raise RuntimeError("requires the pinned Lean 4.24.0")
    if lean is not None:
        lean = str(Path(lean).resolve())
    path = [work,*sorted(HERE.glob(".lake/packages/*/.lake/build/lib/lean"))]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,path)))
    def compile_one(name, src, deps):
        p = work/(name+".lean")
        p.write_text(src)
        if args.emit_only:
            return
        h = hashlib.sha256(src.encode())
        for dep in deps:
            h.update((work/(dep+".verified")).read_bytes())
        digest = h.hexdigest()
        receipt = work/(name+".verified")
        out = work/(name+".olean")
        if args.resume and out.is_file() and receipt.exists() and receipt.read_text()==digest:
            return
        cmd = [lean,"-j1","-s49152","-M1300","--root=.","-o",str(out),p.name]
        print("Checking",name,flush=True)
        res = subprocess.run(cmd,env=env,cwd=work,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        print(res.stdout,end="",flush=True)
        if res.returncode or any(x in res.stdout for x in ["sorryAx","declaration uses 'sorry'","Lean.ofReduceBool","Lean.trustCompiler"]):
            raise RuntimeError((name,res.returncode))
        receipt.write_text(digest)
    compile_one("LocalFanTrace",(HERE/"LocalFanTrace.lean").read_text(),[])
    compile_one("LocalFanRanges",(HERE/"LocalFanRanges.lean").read_text(),["LocalFanTrace"])
    def group(name, modules, deps):
        header = "".join(f"import {d}\n" for d in deps)
        src = "\n".join("\n".join(line for line in (work/(m+".lean")).read_text().splitlines()
                                if not line.startswith("import ")) for m in modules)
        compile_one(name,header+src+"\n",deps)
    first = names.index("LocalFanProgram")
    group("LocalFanOriginalData",names[:first+1],["LocalFanTrace"])
    blocks = [m for m in names if m.startswith("LocalFanChecks")]
    groups = []
    for i in range(0,len(blocks),args.group):
        name = "LocalFanTestGroup"+str(i)
        group(name,blocks[i:i+args.group],["LocalFanOriginalData"])
        groups.append(name)
    suffix = names[first+1+len(blocks):]
    group("LocalFanOriginalIntervals",suffix[:-1],groups+["LocalFanRanges"])
    group("LocalFanOriginalResult",suffix[-1:],["LocalFanOriginalIntervals"])
    if not args.emit_only:
        print("Source closure", (work/"LocalFanOriginalResult.verified").read_text())

if __name__=="__main__":
    main()
