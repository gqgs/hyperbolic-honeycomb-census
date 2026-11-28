"""Generate static projection and registration lemmas shared by the large-table proofs.

Pass --source p2_5 --target p2_0 for one pairing. Imports and build environment
are the same as for archive_coverage_small.py.
"""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
from archive_coverage import HERE, BIG, CASES, projections

NS="Census.ArchiveCoverage.LargeMaps"
def sid(n):return n.upper().replace("_","")
def tag(n):
    c,r=map(int,n[1:].split("_"));return c*16+r


def generate(out,pairs):
    files=["ArchiveCoverage","ArchiveCoverageLanes"]
    def emit(m,deps,rows):
        dest=out/(m+".lean")
        s="".join(f"import {d}\n" for d in deps)+"set_option maxHeartbeats 0\nset_option Elab.async false\nnamespace "+NS+"\n"+"\n".join(rows)+"\nend "+NS+"\n"
        if not dest.is_file() or dest.read_text()!=s:dest.write_text(s)
        files.append(m)
    buckets=dict.fromkeys(n for p in pairs for n in p)
    for n in buckets:
        id=sid(n);d=tag(n);s=n[1:];extra=["trivial_search_"+n] if n in BIG else []
        clean=f"TrivialChain.{n}.cleanOptions" if n in BIG else "by decide +kernel"
        emit("ArchiveCoverageLargeTarget"+id,["ArchiveCoverageLanes",*extra],[
            f"theorem clean{id} : PositiveSearch.clean {n}=true := {clean}",
            f"theorem registered{id} {{m}} (hm : m∈m{s}) : ({d},m)∈Archive.records := by",
            f"  have hit : ({d},m)∈m{s}.map (fun v => ({d},v)) := List.mem_map_of_mem hm",
            "  simp only [Archive.records,List.mem_append]","  tauto"])
    for s,t in pairs:
        a,b=sid(s),sid(t);ns=a+"To"+b
        defs=[f"theorem register{ns} {{m}} (hm : m∈m{t[1:]}) : ({tag(t)},m)∈Archive.records := registered{b} hm"]
        for r,h in projections(s,t):
            code=sum(v<<(9*i) for i,v in enumerate(h));k=ns+"R"+str(r)
            defs+=[f"def map{k} : Nat := {hex(code)}",f"theorem fixed{k} : Static {s} {t} map{k} :=",
                   "  ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩"]
        ds=list(dict.fromkeys(["ArchiveCoverageLargeTarget"+a,"ArchiveCoverageLargeTarget"+b]))
        emit("ArchiveCoverageLarge"+a+b,ds,defs)
    return files


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--source",choices=BIG);p.add_argument("--target",choices=CASES)
    p.add_argument("--work",type=Path,default=HERE/".archive-cover")
    p.add_argument("--dependency",type=Path,action="append",default=[])
    p.add_argument("--run",action="store_true");p.add_argument("--resume",action="store_true")
    exe=HERE.parent/"lean-4.24.0-linux/bin/lean"
    p.add_argument("--lean",type=Path,default=exe if exe.exists() else Path(shutil.which("lean") or "lean"))
    a=p.parse_args();out=a.work.resolve();out.mkdir(exist_ok=True,parents=True)
    pairs=[(s,t) for s in ([a.source] if a.source else ["p2_5","p0_5","p1_4"]) for t in ([a.target] if a.target else CASES)
           if t.split("_")[0]==s.split("_")[0]]
    if not pairs:raise ValueError("no same-link table pair")
    mods=generate(out,pairs)
    if not a.run:return
    if "version 4.24.0," not in subprocess.check_output([str(a.lean),"--version"],text=True):raise ValueError("Use Lean 4.24.0")
    extra=a.dependency or [HERE/d for d in [".anchor-fast",".archive-positive",".archive-edge",".one-release",".finite-positive",".trivial-search",
        ".checked",".trivial-positive/clean/kernel",".trivial-positive/p0",".trivial-positive/p1",".trivial-positive/p2",".trivial-positive/clean/joins"]]
    dirs=[out,*map(Path.resolve,extra),*HERE.glob(".lake/packages/*/.lake/build/lib/lean")]
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,dirs)))
    for m in mods:
        root=HERE if m in ("ArchiveCoverage","ArchiveCoverageLanes") else out
        src=root/(m+".lean");obj=out/(m+".olean")
        deps=[next((d/(z+".olean") for d in dirs if (d/(z+".olean")).is_file()),src)
              for l in src.read_text().splitlines() if l.startswith("import ") for z in [l.split()[1]]]
        if a.resume and obj.is_file() and obj.stat().st_mtime_ns>=max(p.stat().st_mtime_ns for p in [src,*deps]):continue
        print("checking",m,flush=True)
        subprocess.run([str(a.lean),"-j1","-M1000","-s49152","--root=.","-o",str(obj),src.name],cwd=root,env=env,check=True)


if __name__=="__main__":main()
