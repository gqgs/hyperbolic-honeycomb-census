"""Check local type, probe start, return and option support on each archived table.

The compressed JSON proposes the common probe words, a local type at each
state, and allowed return labels. No stored reading, fourth-round key, or
positive endpoint test is used by this generator. Lean checks the classifier
on the literal flag tables and every selected option bit against its arc.
"""
import argparse
import hashlib
import json
import lzma
import os
from pathlib import Path
import shutil
import subprocess
from time import monotonic
from archive_anchor_arithmetic import dispatch, PACKET
from archive_positive import CASES
from three_cap_positive import table_data,lane

HERE=Path(__file__).resolve().parent
NS="Census.ArchiveAnchorStatic.Certificate"
PREFIX="set_option maxHeartbeats 0\nset_option maxRecDepth 100000\nset_option Elab.async false\n"
PRE=PREFIX+"namespace "+NS+"\nopen Census.ArchiveEdge Census.ArchiveAnchorArithmetic\n"
END="end "+NS+"\n"


def array(xs):
    return "["+",".join(map(str,xs))+"]"


def slot_word(xs,width):
    if any(not 0<=v<1<<width for v in xs):
        raise ValueError("packed lane overflow")
    return hex(sum(x<<(i*width) for i,x in enumerate(xs)))


def local_classifier(cases):
    """Use the quotient transition graph only to propose common positive tests."""
    graph={}
    owner={}
    for case,entry in cases.items():
        for name,tab in entry["tables"].items():
            n,*rest=table_data(name)
            t=tab["types"]
            for q in range(n):
                val=lane(rest[3],q)%7
                adj=tuple(t[lane(s,q)] for s in rest[:3])
                if graph.setdefault(t[q],(val,adj))!=(val,adj):
                    raise ValueError("inconsistent proposed local type")
                if owner.setdefault(t[q],int(case[1:]))!=int(case[1:]):
                    raise ValueError("type occurs in different link cases")
    ids=sorted(graph)
    def obs(z,w):
        for r in w:z=graph[z][1][r]
        return graph[z][0]
    words=[()]
    sig={z:obs(z,()) for z in ids}
    while len(set(sig.values()))<len(ids):
        candidates=sorted({(r,*w) for r in range(3) for w in words}-set(words))
        def score(w):
            return len({(sig[z],obs(z,w)) for z in ids})
        w=max(candidates,key=score)
        if score(w)<=len(set(sig.values())):raise ValueError("types indistinguishable")
        words.append(w);sig={z:8*s+obs(z,w) for z,s in sig.items()}
    print(len(ids),"local types;",len(words),"common tests; longest word",max(map(len,words)),flush=True)
    return words,sorted((v,k) for k,v in sig.items()),sorted(owner.items())


def generate(out,packet,selected):
    raw=lzma.decompress(packet.read_bytes())
    if hashlib.sha256(raw).hexdigest()!=PACKET:raise ValueError("unexpected anchor data")
    cases=json.loads(raw)["cases"]
    out.mkdir(exist_ok=True,parents=True)
    mods=["ArchiveAnchorStatic"]
    def save(mod,imports,body):
        text="".join("import "+m+"\n" for m in imports)+PRE+("" if mod=="ArchiveAnchorStaticClassifier" else "open Census.ArchiveAnchorArithmetic.Packet\n")+body+END
        dest=out/(mod+".lean")
        if not dest.is_file() or dest.read_text()!=text:dest.write_text(text)
        mods.append(mod)
    words,decode,owner=local_classifier(cases)
    common="ArchiveAnchorStaticClassifier"
    defs=["def classifier : Lexicon := ⟨"+array(map(array,words))+", fun sig => "+dispatch("sig",decode)+"⟩",
          "def linkOf (t : Nat) : Nat := "+dispatch("t",owner)]
    def word_fun(name,entries):
        return "def "+name+" (x : Nat) : LocalWord := match x with\n"+"".join(
            f"  | {key} => {array([r-1 for r in w])}\n" for key,w in entries)+"  | _ => []"
    for case,entry in cases.items():
        defs.extend((word_fun(case+"Probes",enumerate(entry["probes"])),
                     word_fun(case+"Back",sorted((int(z),w) for z,w in entry["returnWords"].items())),
                     f"def {case}Setup : Setup := ⟨{entry['anchorType']},{case}Probes,{case}Back⟩"))
    save(common,["ArchiveAnchorStatic"],"\n\n".join(defs)+"\n")
    for name in selected:
        case=name.split("_")[0]
        entry=cases[case]["tables"][name];s=name[1:];f="F"+s;lay="layL"+s
        prefix="ArchiveAnchorStatic"+name.upper().replace("_","")
        lab=entry["types"];roots=entry["roots"];sites=sum(entry["probeSites"],[]);post=entry["post"]
        source=[f"def {f} : Census.ArchiveAnchorStatic.Frame := ⟨",
                f"  fun x => slot {slot_word(lab,9)} x, fun i => slot {slot_word(roots,9)} i,",
                f"  fun j => slot {slot_word(sites,9)} j, fun x => ({slot_word(post,11)} >>> (11*x)) % 2048⟩"]
        # Use a separate base so every subsequent support module can share proofs.
        source.extend([f"theorem labels{s} : ∀ x : Fin {name}.n, classifier.color {name} x = {f}.label x.val := by decide +kernel",
                       f"theorem originCase{s} : ∀ x : Fin {name}.n, linkOf ({f}.label x.val) = {case[1:]} := by decide +kernel"])
        big=name in {"p0_5","p1_4","p2_5"}
        deps=[common,"AnchorPacketL"+s]
        if big:deps.append("trivial_search_"+name)
        save(prefix+"Base",deps,"\n".join(source)+"\n")
        current=[];blocks=[];size=0
        def flush():
            nonlocal current,size
            if current:
                mod=prefix+"Box"+str(len(blocks));save(mod,[prefix+"Base"],"\n".join(current)+"\n")
                blocks.append(mod);current=[];size=0
        for q0,entries in sorted(entry["supports"].items(),key=lambda z:int(z[0])):
            q=int(q0)
            def proof(xs):
                if len(xs)==1:
                    v,mask=xs[0];bits=int(mask,16);opts=[]
                    while bits:
                        b=bits&-bits;bits-=b;opts.append(b.bit_length()-1)
                    return f"(boxOne {v} {mask} {array(opts)} (by decide +kernel) (by decide +kernel))"
                m=len(xs)//2
                return f"(boxSplit {xs[m][0]} {proof(xs[:m])} {proof(xs[m:])})"
            current.extend([f"theorem siteBox{s}_{q} : BoxSound {name} {q} {f}.post (boxL{s}_{q}) :=", "  "+proof(entries)])
            size+=len(entries)
            if size>=400:flush()
        flush()
        clean=f"TrivialChain.{name}.cleanOptions" if big else "by decide +kernel"
        body=[f"theorem checked{s} : Checked {name} classifier {case}Setup {lay} {f} := by",
              "  refine ⟨by decide +kernel, "+clean+", labels"+s+", by decide +kernel, by decide +kernel,",
              "    by decide +kernel, by decide +kernel, ?_⟩",
              f"  change ∀ (u : Fin {len(roots)}) (j : Fin {len(entry['probeSites'][0])}), _",
              "  intro u j","  fin_cases u <;> fin_cases j"]
        body.extend(f"  · exact siteBox{s}_{q}" for q in sites)
        body.append(f"#print axioms checked{s}")
        save(prefix,blocks,"\n".join(body)+"\n")
    if set(selected)==set(CASES):
        imports=["ArchiveNamedRealizations","AnchorPacketLookup"]+["ArchiveAnchorStatic"+n.upper().replace("_","") for n in CASES]
        body=["def caseSetup (c : Nat) : Setup := match c with"]
        for c in cases:body.append(f"  | {c[1:]} => {c}Setup")
        body+=["  | _ => p0Setup","def caseWidth (c : Nat) : Nat := match c with"]
        for c,ent in cases.items():body.append(f"  | {c[1:]} => {len(ent['probes'])}")
        body+=["  | _ => 0",
               "theorem table {tag : Nat} {p : Problem} (h : ArchiveNamedRealizations.tableFor tag = some p) :",
               "    ∃ F : Census.ArchiveAnchorStatic.Frame, Checked p classifier (caseSetup (tag/16)) (layout tag) F ∧",
               "      (layout tag).probes = caseWidth (tag/16) ∧ ∀ x : Fin p.n, linkOf (classifier.color p x) = tag/16 := by",
               "  unfold ArchiveNamedRealizations.tableFor at h","  split at h"]
        for n in CASES:
            v=n[1:]
            body.extend(["  · cases h",f"    exact ⟨F{v},checked{v},rfl,fun x => (congrArg linkOf (labels{v} x)).trans (originCase{v} x)⟩"])
        body+=["  · contradiction","#print axioms table"]
        save("ArchiveAnchorStaticNamed",imports,"\n".join(body)+"\n")
    return mods


def main():
    pa=argparse.ArgumentParser(description=__doc__)
    pa.add_argument("--work",type=Path,default=HERE/".anchor-static")
    pa.add_argument("--packet",type=Path,default=HERE/".archive-edge/anchor-support.json.xz")
    pa.add_argument("--layout-dir",type=Path,default=HERE/".anchor-fast")
    pa.add_argument("--dependency",type=Path,action="append",default=[])
    pa.add_argument("--table",choices=CASES,action="append")
    pa.add_argument("--run",action="store_true")
    pa.add_argument("--resume",action="store_true")
    local=HERE.parent/"lean-4.24.0-linux/bin/lean"
    pa.add_argument("--lean",type=Path,default=local if local.exists() else Path(shutil.which("lean") or "lean"))
    a=pa.parse_args();out=a.work.resolve()
    mods=generate(out,a.packet,a.table or CASES)
    if not a.run:return
    if "version 4.24.0," not in subprocess.check_output([str(a.lean),"--version"],text=True):
        raise ValueError("Use Lean 4.24.0")
    extra=a.dependency or [HERE/d for d in [".archive-edge",".archive-positive",".one-release",".finite-positive",".trivial-search",".checked",".trivial-positive/clean/kernel",".trivial-positive/p0",
        ".trivial-positive/p1",".trivial-positive/p2",".trivial-positive/clean/joins"]]
    dirs=[out,a.layout_dir.resolve(),*map(Path.resolve,extra),*HERE.glob(".lake/packages/*/.lake/build/lib/lean")]
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,dirs)))
    for m in mods:
        src=(HERE if m=="ArchiveAnchorStatic" else out)/(m+".lean");dest=out/(m+".olean")
        deps=[d/(dep+".olean") for line in src.read_text().splitlines() if line.startswith("import ")
              for dep in [line.split()[1]] for d in dirs if (d/(dep+".olean")).is_file()][:1000]
        if a.resume and dest.is_file() and dest.stat().st_mtime_ns>=max(p.stat().st_mtime_ns for p in [src,*deps]):continue
        start=monotonic();print("checking",m,flush=True)
        subprocess.run([str(a.lean),"-j1","-M1350","-s49152","--root=.","-o",str(dest),src.name],
                       cwd=src.parent,env=env,check=True)
        print(m,round(monotonic()-start,1),"seconds",flush=True)


if __name__=="__main__":main()
