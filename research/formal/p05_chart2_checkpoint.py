"""Fresh kernel replay for the bounded p0_5 chart-2 reduction.
Run after the private wide-relabeling, positive-column, singleton exclusion,
and chart 9/33 releases. Dependency paths may be supplied explicitly. Generated
shards contain proofs only and are reconstructed from Tables.lean on each run.
"""
import argparse
import hashlib
import os
from pathlib import Path
import subprocess

import p05_chart2_zeros as cubes

HERE=Path(__file__).resolve().parent

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--work",type=Path,default=HERE/".p05-chart2/release")
    ap.add_argument("--dependency",type=Path,action="append",default=[])
    ap.add_argument("--lean",type=Path,default=HERE.parent/"lean-4.24.0-linux/bin/lean")
    ap.add_argument("--emit-only",action="store_true")
    arg=ap.parse_args();work=arg.work.resolve();work.mkdir(parents=True,exist_ok=True)
    cubes.WORK=work
    if "version 4.24.0," not in subprocess.check_output([str(arg.lean),"--version"],text=True):
        raise ValueError("the release requires pinned Lean 4.24.0")
    default=[".wide-canonical",".branch-intersections/olean",".p05-upper/charts",".p05-upper",".dead-options",
             ".trivial-positive/p0",".trivial-positive",".trivial-search",".trivial-prefix",".bit-rup-work",
             ".finite-positive",".finite-new",".one-release",".checked"]
    deps=[p.resolve() for p in arg.dependency] or [HERE/p for p in default]
    if any(p==work for p in deps):raise ValueError("output is already an upstream directory")
    dirs=[work,*deps,*sorted((HERE/".lake/packages").glob("*/.lake/build/lib/lean"))]
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,dirs)))
    zero=cubes.ZeroCube([2,49]).generate_cube()
    nonzero=cubes.UpperCube([2,51,355,385]).generate_cube()
    mods=["P05Chart2Cut","P05Chart2Pair","P05Chart2Symmetry",*zero,"P05Chart2TwoBranches",*nonzero,"P05Chart2Bounds","P05Chart2Orbit"]
    digest=hashlib.sha256();generated=set(zero+nonzero)
    for m in mods:
        source=(work if m in generated else HERE)/(m+".lean")
        digest.update(f"{hashlib.sha256(source.read_bytes()).hexdigest()}  {m}.lean\n".encode())
        if arg.emit_only:continue
        subprocess.run([str(arg.lean.resolve()),"-j1","-M680","-s49152","--root=.","-o",str(work/(m+".olean")),
                        source.name],cwd=source.parent,env=env,check=True)
        print("checked",m,flush=True)
    print("modules",len(mods),"ordered-source-manifest SHA256",digest.hexdigest())
if __name__=="__main__":main()
