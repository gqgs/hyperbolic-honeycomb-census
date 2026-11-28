"""Regenerate and kernel-check full archive coverage for the 32 settled tables.

Small nonempty inputs reuse the original fullSolutions enumerations or exact
cardinalities. The 16 empty opposite-cap cases use the existing impossibility
theorems. Each projection is verified on the original transitions of the two
assemblies; the target names belong to RegisterTotals.records.
"""
import argparse
import hashlib
import os
from pathlib import Path
import lzma
import shutil
from time import sleep
import subprocess
from time import monotonic

from archive_coverage import BIG,CASES,HERE,NAMES,SMALL,bits,combine,marks,named,projections,table

PRE="set_option maxHeartbeats 0\nset_option maxRecDepth 100000\nset_option Elab.async false\n"
NS="Census.ArchiveCoverage.Small"
OPEN="open TrivialMask EndpointRegister\n"
DIGEST="fb228e26fc1d017dbf4f9cf5b3f51ab125c33846f0d5f806eb9b4b62b344be5e"


def lit(xs):return "["+",".join(map(str,xs))+"]"


def generate(pack,out,subset):
    if hashlib.sha256(pack.read_bytes()).hexdigest()!=DIGEST:raise ValueError("unrecognized cover witness")
    blob=lzma.decompress(pack.read_bytes());nms=named()
    targets=[(n,m) for n in CASES for m in nms[n]];output=["ArchiveCoverage"];offset=0
    def emit(mod,deps,lines):
        s="".join(f"import {m}\n" for m in deps)+PRE+"namespace "+NS+"\n"+OPEN+"\n".join(lines)+"\nend "+NS+"\n"
        dest=out/(mod+".lean")
        if not dest.is_file() or dest.read_text()!=s:dest.write_text(s)
        output.append(mod)
    def sid(n):return n.upper().replace("_","")
    def tag(n):
        c,s=map(int,n[1:].split("_"));return 16*c+s
    def vals(n):return [v for _,v in table(n)[-1]]
    for n in NAMES:
        if n in BIG:offset+=BIG[n];continue
        rows=marks(n,[]);starts=offset;offset+=len(rows)
        if n not in subset:continue
        code="ArchiveCoverage"+sid(n);base=code+"Maps";tables={};frames={};entries=[]
        for j,m in enumerate(rows):
            i=starts+j;word=int.from_bytes(blob[3*i:3*i+3],"little")
            target,dest=targets[word%16384];r=word//16384
            tables[target]=None
            if (target,r) not in frames:
                adj=dict(projections(n,target))[r];frames[target,r]=sum(v<<(9*x) for x,v in enumerate(adj))
            entries.append((m,target,dest,r))
        defs=[]
        for t in tables:
            d=tag(t);s=t[1:];cl=sid(n)+"To"+sid(t)
            defs.extend([f"theorem register{cl} {{m}} (hm : m∈m{s}) : ({d},m)∈Archive.records := by",
                         f"  have hit : ({d},m) ∈ m{s}.map (fun v => ({d},v)) := List.mem_map_of_mem hm",
                         "  simp only [Archive.records,List.mem_append]","  tauto"])
        for (t,r),h in frames.items():
            name=sid(n)+"To"+sid(t)+"R"+str(r)
            defs.extend([f"def map{name} : Nat := {hex(h)}",
                         f"theorem fixed{name} : Static {n} {t} map{name} := ",
                         "  ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩"])
        emit(base,["ArchiveCoverage"],defs)
        blocks=[];allrows=[]
        for k in range(0,len(rows),24):
            mod=code+"B"+str(k);fs=[]
            for j,(m,t,d,r) in enumerate(entries[k:k+24],k):
                ss=list(bits(m));ts=list(bits(d))
                cl=sid(n)+"To"+sid(t);h=cl+"R"+str(r);lbl=sid(n)+"_"+str(j)
                es=combine(ss,vals(n));et=combine(ts,vals(t))
                fs.extend([f"theorem row{lbl} : Covered {n} {hex(m)} := by",
                    f"  refine ⟨({tag(t)},{hex(d)}),{t},register{cl} (by decide +kernel),rfl,?_⟩",
                    f"  exact of_words (e:={hex(es)}) (f:={hex(et)}) {lit(ss)} {lit(ts)} (fixed{h})",
                    "    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)"])
                allrows.append((hex(m),"row"+lbl))
            emit(mod,[base],fs);blocks.append(mod)
        pool="witnesses"+sid(n); rowsref="m"+n[1:]
        defs=[f"private def {pool} : List {{m : Nat // Covered {n} m}} := "+
              lit("⟨"+v+","+r+"⟩" for v,r in allrows)]
        deps=blocks[:]
        if n in SMALL:
            src=SMALL[n];deps.append(src)
            defs.extend([f"private theorem input{sid(n)} : (fullSolutions {n}).all (fun s => ({pool}.map Subtype.val).contains (mask s)) = true := by",
                         f"  rw [{src}.complete]","  decide +kernel",
                         f"theorem covered{sid(n)} {{s}} (member : s∈fullSolutions {n}) : Covered {n} (mask s) := by",
                         f"  have h := List.all_eq_true.mp input{sid(n)} s member",
                         "  obtain ⟨v,_,eq⟩ := List.mem_map.mp (List.contains_iff_mem.mp h)","  exact eq ▸ v.property"])
        else:
            deps+=["FullLink","ArchiveMatch"+sid(n)]
            defs.extend([f"theorem covered{sid(n)} {{s}} (member : s∈fullSolutions {n}) : Covered {n} (mask s) := by",
                f"  have included : {rowsref} ⊆ rawMasks {n} := fun _ h => ArchiveMatch{sid(n)}.recorded _ h",
                f"  have size : (rawMasks {n}).length ≤ {rowsref}.length := by rw [rawMasks,List.length_map,count{n[1]}]; decide +kernel",
                f"  have perm := (List.subperm_of_subset (show {rowsref}.Nodup by decide +kernel) included).perm_of_length_le size",
                f"  have h : mask s ∈ {rowsref} := perm.mem_iff.mpr (List.mem_map_of_mem member)",
                f"  have eq : {rowsref}={pool}.map Subtype.val := by decide +kernel",
                "  rw [eq] at h","  obtain ⟨v,_,he⟩ := List.mem_map.mp h","  exact he ▸ v.property"])
        defs.append(f"#print axioms covered{sid(n)}");emit(code,deps,defs)
    if set(subset)==set(NAMES)-BIG.keys():
        full=[f"p{c}_{r}" for c,top in [(0,5),(1,4),(2,5),(3,15),(4,0),(5,0)] for r in range(top+1)]
        small=[n for n in full if n not in BIG]
        nonempty=[n for n in small if not n.startswith("p3_")]
        body=["attribute [local irreducible] fullSolutions",
            "private def Safe (p : Problem) : Prop := p≠p0_5 → p≠p1_4 → p≠p2_5 → ∀ s∈fullSolutions p, Covered p (mask s)",
            "private theorem addSafe {p : Problem} {ps : List Problem} (one : Safe p) (tail : ∀ q∈ps,Safe q) : ∀ q∈p::ps,Safe q := by",
            "  intro q h; rcases List.mem_cons.mp h with rfl | h","  · exact one","  · exact tail q h"]
        for n in full:
            label=sid(n)
            if n in BIG:
                body.append(f"private theorem ok{label} : Safe {n} := fun h0 h1 h2 _ _ => (h{n[1]} rfl).elim")
            elif n.startswith("p3_"):
                body.extend([f"private theorem ok{label} : Safe {n} := by","  intro _ _ _ s hs",
                    f"  have nil : fullSolutions {n}=[] := List.eq_nil_of_length_eq_zero OppositeBalance.empty{n[3:]}",
                    "  exact (List.not_mem_nil (nil ▸ hs)).elim"])
            else:
                body.append(f"private theorem ok{label} : Safe {n} := fun _ _ _ _ hs => covered{label} hs")
        safe="(fun _ h => (List.not_mem_nil h).elim)"
        for n in reversed(full):safe=f"(addSafe (p:={n}) ok{sid(n)} {safe})"
        body+=["private theorem certified : ∀ p∈"+lit(full)+", Safe p := "+safe,
               "theorem all_small {p : Problem} (hp : p∈suppliedTables)",
               "    (h0 : p≠p0_5) (h1 : p≠p1_4) (h2 : p≠p2_5)",
               "    {s} (member : s∈fullSolutions p) : Covered p (mask s) := certified p hp h0 h1 h2 s member",
               "private theorem addCount {p : Problem} {ps : List Problem} {n : Nat} {ns : List Nat}",
               "    (head : (fullSolutions p).length=n) (tail : ps.map (fun q => (fullSolutions q).length)=ns) :",
               "    (p::ps).map (fun q => (fullSolutions q).length)=n::ns := congrArg₂ List.cons head tail"]
        counts=[0 if n.startswith("p3_") else len(marks(n,[])) for n in small];term="rfl"
        for n in reversed(small):
            h=(f"OppositeBalance.empty{n[3:]}" if n.startswith("p3_") else (SMALL[n]+".raw_count" if n in SMALL else "count"+n[1]))
            term=f"(addCount (p:={n}) {h} {term})"
        body+=["private theorem lengths : "+lit(small)+".map (fun p => (fullSolutions p).length)="+lit(counts)+" := "+term,
               "theorem settled_positions : ("+lit(small)+".map (fun p => (fullSolutions p).length)).sum=442 := by",
               "  rw [lengths]; rfl","#print axioms all_small","#print axioms settled_positions"]
        emit("ArchiveCoverageSmall",["OppositeTables",*("ArchiveCoverage"+sid(n) for n in nonempty)],body)
        output.extend(["ArchiveCoverageRange","ArchiveCoverageSmallRange"])
    return output


def main():
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument("--work",type=Path,default=HERE/".archive-cover");a.add_argument("--packet",type=Path,default=HERE/"archive_coverage.xz")
    a.add_argument("--table",choices=[n for n in NAMES if n not in BIG],action="append")
    a.add_argument("--dependency",type=Path,action="append",default=[])
    a.add_argument("--run",action="store_true");a.add_argument("--resume",action="store_true")
    local=HERE.parent/"lean-4.24.0-linux/bin/lean"
    a.add_argument("--lean",type=Path,default=local if local.is_file() else Path(shutil.which("lean") or "lean"))
    p=a.parse_args();out=p.work.resolve();out.mkdir(parents=True,exist_ok=True)
    mods=generate(p.packet,out,p.table or set(NAMES)-BIG.keys())
    if not p.run:return
    if "version 4.24.0," not in subprocess.check_output([str(p.lean),"--version"],text=True):raise ValueError("Lean 4.24.0 required")
    dirs=[out,*(p.dependency or [HERE/d for d in [".anchor-fast",".anchor-static",".archive-positive",".archive-edge",".one-release",".finite-positive",
           ".trivial-search",".checked",".trivial-positive/clean/kernel",".trivial-positive/p0",".trivial-positive/p1",".trivial-positive/p2",".trivial-positive/clean/joins"]]),*HERE.glob(".lake/packages/*/.lake/build/lib/lean")]
    dirs=[d.resolve() for d in dirs];env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,dirs)))
    for m in mods:
        src=(HERE if m in ("ArchiveCoverage","ArchiveCoverageRange","ArchiveCoverageSmallRange") else out)/(m+".lean");obj=out/(m+".olean")
        deps=[next((d/(mod+".olean") for d in dirs if (d/(mod+".olean")).exists()),src)
              for line in src.read_text().splitlines() if line.startswith("import ") for mod in [line.split()[1]]]
        if p.resume and obj.exists() and obj.stat().st_mtime_ns>=max(f.stat().st_mtime_ns for f in [src,*deps]):continue
        start=monotonic();print("checking",m,flush=True)
        proc=subprocess.Popen([str(p.lean),"-j1","-M1000","-s49152","--root=.","-o",str(obj),src.name],cwd=src.parent,env=env)
        while proc.poll() is None:
            status=Path(f"/proc/{proc.pid}/status")
            if status.exists():
                vals=[int(row.split()[1]) for row in status.read_text().splitlines() if row.startswith("RssAnon:")]
                if vals and vals[0]>950*1024:
                    proc.kill();proc.wait()
                    raise RuntimeError(f"{m} exceeded the 950 MiB anonymous-memory budget")
            sleep(0.3)
        if proc.returncode:raise RuntimeError(f"{m} failed with exit {proc.returncode}")
        print(m,round(monotonic()-start,1),"seconds",flush=True)


if __name__=="__main__":main()
