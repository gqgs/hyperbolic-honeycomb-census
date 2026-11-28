"""Match canonical masks to original selector markings using completed positive proofs.

After trivial_positive_release.py, run from formal/

    python3 archive_positive.py --release /tmp/coxeter-positive --output /tmp/coxeter-archive --named-register --rss-kib 2100000

Use --only-case p2_5 for one table. The three largest groups reuse the prior
j-indexed positive proofs. The other twelve directly check 107 original
selector leaves. --named-register checks the literal Census.Archive.records
from the original register generator and their case tags. With the universal
physical release already built, add --geometry-dir /path/to/physical/oleans
under lake env to derive the geometric realization of each named record.
The original three long register modules are split at declaration boundaries.
The completed bridge-source manifest can be independently checked from the
archive-proof-sources subdirectory with sha256sum -c ../archive-sources.sha256.
Use --resume after interruption. The generator chooses witnesses; Lean checks each.
"""
import argparse
import ast
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import time

HERE=Path(__file__).resolve().parent
BIG={"p0_5":28354,"p1_4":29160,"p2_5":31912}
CASES=["p0_0","p0_1","p0_2","p0_5","p1_0","p1_1","p1_2","p1_3","p1_4",
       "p2_0","p2_1","p2_2","p2_5","p4_0","p5_0"]
EXPECTED=[2,4,15,3032,4,8,6,44,3682,2,3,17,3421,1,1]


def write(path,text):
    if not path.is_file() or path.read_text()!=text:
        path.write_text(text)


def tree(xs,fn):
    if len(xs)==1:
        return xs[0]
    k=len(xs)//2
    return fn(tree(xs[:k],fn),tree(xs[k:],fn))


def generate(out, formal, raw, name, runtime):
    case=name[1:]
    stem="ArchiveMatch"+name.upper().replace("_","")
    blocks=[(b,list(map(int,ast.literal_eval(xs)))) for b,xs in
            re.findall(r"^def (m"+case+r"b\d+) : List Nat := (\[.*\])$",runtime,re.M)]
    size=sum(len(xs) for _,xs in blocks)
    if size!=EXPECTED[CASES.index(name)]:
        raise ValueError("wrong archive size for "+name)
    modules=[]
    def save(mod,imports,lines):
        text="\n".join([*["import "+i for i in imports],"", "set_option Elab.async false",
          "set_option maxHeartbeats 0","set_option maxRecDepth 100000",
          "namespace Census."+stem,"open ArchivePositive TrivialPositive TrivialMask",
          *lines,"end Census."+stem,""])
        write(out/(mod+".lean"),text)
        modules.append(mod)
    base=stem+"Base"
    if name in BIG:
        line=next(s for s in (formal/"Tables.lean").read_text().splitlines()
                  if s.startswith("def "+name+" :"))
        rows=ast.literal_eval(re.search(r"\],(\[\[.*\]\])⟩$",line)[1])
        options=len(re.findall(r"⟨\d+,\d+⟩",line))
        rwords=[sum(1<<i for i in row) for row in rows]
        cases=list(map(int,(raw/(name+".masks")).read_text().splitlines()))
        pos={m:j for j,m in enumerate(cases)}
        if len(pos)!=len(cases) or len(cases)!=BIG[name]:
            raise ValueError("wrong positive input count")
        ns="TrivialPositive"+name.upper().replace("_","")+"N"+str(len(pos))
        save(base,["ArchivePositive","RuntimeData",ns+"Positive"],
             ["def words : List Nat := ["+",".join(map(hex,rwords))+"]",
              f"theorem words_eq : words = {name}.rows.map mask := by decide +kernel"])
    else:
        save(base,["ArchivePositive","RuntimeData"],[])
    for first in range(0,len(blocks),4):
        defs=[]
        for b,xs in blocks[first:first+4]:
            if name in BIG:
                pairs=[]
                for m in xs:
                    digits=[]
                    for rw in rwords:
                        w=rw&m
                        if w==0 or w&(w-1):
                            raise ValueError(f"{b}: canonical mask violates row intersection")
                        digits.append(w.bit_length()-1)
                    packed=sum(i<<(10*k) for k,i in enumerate(digits))
                    pairs.append(f"({pos[m]},{hex(packed)})")
                defs.extend([f"private def {b}w : List (Nat × Nat) := ["+",".join(pairs)+"]",
                     f"theorem good{b} : Recorded {name} {b} := ",
                     f"  block_sound good_{name} {ns}.accepted words_eq _ {b}w",
                     f"    (show {hex(1<<options)} = 2^{name}.options.size by decide +kernel)",
                     "    (by decide +kernel)"])
            else:
                leaves=[]
                for i,m in enumerate(xs):
                    leaf=f"one{b}_{i}"
                    defs.extend([f"private theorem {leaf} : Recorded {name} [{m}] := by",
                          "  intro a ha; obtain rfl := List.mem_singleton.mp ha",
                          "  exact direct (by decide +kernel)"])
                    leaves.append(leaf)
                defs.append(f"theorem good{b} : Recorded {name} {b} := "+
                            tree(leaves,lambda a,b:f"(join {a} {b})"))
        save(stem+"Block"+str(first),[base],defs)
    save(stem,modules[1:],[f"theorem recorded : Recorded {name} m{case} := "+
            tree(["good"+b for b,x in blocks],lambda a,b:f"(join {a} {b})"),
            "#print axioms recorded"])
    return modules


TABLE_INDEX=dict(zip(CASES,[0,1,2,5,6,7,8,9,10,11,12,13,16,33,34]))


def geometry_case(out, name):
    case=name[1:]
    stem="ArchiveMatch"+name.upper().replace("_","")
    mod=stem+"Geometry"
    i=TABLE_INDEX[name]
    write(out/(mod+".lean"),"\n".join(["import ArchivePositiveGeometry","import "+stem,
         "namespace Census."+stem,"open EndpointRegister ArchivePositiveGeometry",
         f"theorem supplied : {name} ∈ suppliedTables := List.mem_iff_getElem.mpr ⟨{i},by decide,rfl⟩",
         f"theorem realized (m : Nat) (hm : m ∈ m{case}) : Realized {name} m :=",
         "  of_membership supplied (recorded m hm)","#print axioms realized","end Census."+stem,""]))
    return mod


def combined(out, geometry=False):
    ns=["ArchiveMatch"+name.upper().replace("_","") for name in CASES]
    case_mods=[n+("Geometry" if geometry else "") for n in ns]
    mod="ArchiveRealizedTables" if geometry else "ArchiveMatchedTables"
    lines=[*["import "+m for m in case_mods],"set_option maxHeartbeats 0","set_option maxRecDepth 100000","namespace Census."+mod,
           "open ArchivePositive"+(" ArchivePositiveGeometry" if geometry else "")]
    if geometry:
        lines.extend(["theorem every (row : Nat × Problem × List Nat) (h : row ∈ Census.archive) :",
                      "    ∀ m ∈ row.2.2, Realized row.2.1 m := by"])
    else:
        lines.extend(["theorem every (row : Nat × Problem × List Nat) (h : row ∈ Census.archive) :",
                      "    Recorded row.2.1 row.2.2 := by"])
    lines.extend(["  simp only [Census.archive,List.mem_cons,List.not_mem_nil,or_false] at h",
                  "  rcases h with "+" | ".join(["rfl"]*len(ns))])
    lines.extend(["  · exact "+n+(".realized" if geometry else ".recorded") for n in ns])
    if not geometry:
        lines.extend([f"private theorem size{p[1:]} : m{p[1:]}.length = {n} := by decide +kernel"
                      for p,n in zip(CASES,EXPECTED)])
        lines.extend(["theorem registeredCount : ((Census.archive.map (fun row => row.2.2.length)).sum) = 10242 := by",
             "  simp only [Census.archive,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,"+
             ",".join("size"+p[1:] for p in CASES)+"] <;> decide +kernel","#print axioms registeredCount"])
    lines.extend(["#print axioms every","end Census."+mod,""])
    write(out/(mod+".lean"),"\n".join(lines))
    return mod

def named_bridge(out, geometry):
    mod="ArchiveNamedRealizations" if geometry else "ArchiveNamedMarkings"
    mods=["ArchiveMatch"+p.upper().replace("_","")+("Geometry" if geometry else "") for p in CASES]
    lines=["import RegisterTotals",*["import "+m for m in mods],"set_option maxHeartbeats 0","set_option maxRecDepth 100000", "namespace Census."+mod,
           ("open ArchivePositiveGeometry" if geometry else "open TrivialMask"),
           "def tableFor : Nat → Option Problem"]
    for p in CASES:
        c,g=map(int,p[1:].split("_"))
        lines.append(f"  | {16*c+g} => some {p}")
    lines.append("  | _ => none")
    goal="Realized p r.2" if geometry else "r.2 ∈ rawMasks p"
    lines.extend(["theorem each (r : Nat × Nat) (h : r ∈ Census.Archive.records) :",
             "    ∃ p, tableFor r.1 = some p ∧ "+goal+" := by",
             "  simp only [Census.Archive.records,List.mem_append,or_assoc] at h",
             "  rcases h with "+" | ".join(["h"]*len(CASES))])
    for p in CASES:
        th="ArchiveMatch"+p.upper().replace("_","")+(".realized" if geometry else ".recorded")
        lines.extend(["  · obtain ⟨m,hm,rfl⟩ := List.mem_map.mp h",
                      f"    exact ⟨{p},rfl,{th} m hm⟩"])
    lines.extend(["#print axioms each","theorem certificate : Census.Archive.records.length = 10242 ∧",
          "    ∀ r ∈ Census.Archive.records, ∃ p, tableFor r.1 = some p ∧ "+goal+" :=",
          "  ⟨Census.Archive.recordsLength,each⟩","#print axioms certificate","end Census."+mod,""])
    write(out/(mod+".lean"),"\n".join(lines))
    return mod


def prepare_register(rel, out):
    stage=out/"register-input"
    f=stage/"formal"
    f.mkdir(exist_ok=True,parents=True)
    fingerprint=hashlib.sha256()
    for name,source in [("formal/register.py",HERE/"register.py"),
                        ("formal/generate.py",rel/"source/formal/generate.py"),
                        ("audit_geometry.py",rel/"source/audit_geometry.py"),
                        ("paper/witnesses.txt.xz",rel/"source/paper/witnesses.txt.xz")]:
        fingerprint.update(hashlib.sha256(source.read_bytes()).digest())
        dest=stage/name
        dest.parent.mkdir(exist_ok=True,parents=True)
        if not dest.is_file() or source.read_bytes()!=dest.read_bytes():
            shutil.copy2(source,dest)
    stamp=stage/"register.sha256"
    expected=fingerprint.hexdigest()
    if not (stamp.is_file() and stamp.read_text()==expected and (f/"RegisterTotals.lean").is_file()):
        subprocess.run([os.environ.get("PYTHON","python3"),"register.py"],cwd=f,check=True)
        stamp.write_text(expected)
    return f



def register_modules(out, source, table):
    """Split only compilation units; each original declaration stays verbatim."""
    case=table[1:]
    final="Register.G"+case
    if table not in BIG:
        return [final]
    original=(source/"Register"/("G"+case+".lean")).read_text()
    group="G"+case
    start=original.index("theorem ok"+group+"b0 ")
    finish=original.index("theorem ok"+group+" :")
    base,leaves,terminal=original[:start],original[start:finish],original[finish:]
    blocks=re.findall(r"(?ms)^theorem .*?(?=^theorem |\Z)",leaves)
    if not blocks or "".join(blocks)!=leaves:
        raise ValueError("could not preserve original leaf declarations: "+table)
    prefix="RegisterSplit."+group
    data=prefix+"Data"
    namespace="namespace Census.Archive\n"
    close="end Census.Archive\n"
    common="set_option maxHeartbeats 0\nset_option maxRecDepth 100000\n"+namespace
    def put(mod, body):
        path=out/Path(*mod.split(".")).with_suffix(".lean")
        path.parent.mkdir(exist_ok=True,parents=True)
        write(path,body)
    put(data,base+close)
    modules=[data]
    for first in range(0,len(blocks),4):
        shard=prefix+"B"+str(first)
        put(shard,"import "+data+"\n"+common+"".join(blocks[first:first+4])+close)
        modules.append(shard)
    put(final,"".join("import "+m+"\n" for m in modules[1:])+common+terminal)
    return [*modules,final]


def trust_root(out):
    mod="ArchiveNamedTrust"
    write(out/(mod+".lean"),"import ArchiveNamedMarkings\nimport ArchiveNamedRealizations\n"+
          "#print axioms Census.ArchiveNamedMarkings.certificate\n"+
          "#print axioms Census.ArchiveNamedRealizations.certificate\n")
    return mod


def verify_trust(text):
    permitted={"propext","Classical.choice","Quot.sound"}
    for ns in ["ArchiveNamedMarkings","ArchiveNamedRealizations"]:
        name="Census."+ns+".certificate"
        match=re.search(r"'"+re.escape(name)+r"' depends on axioms: \[([^\]]*)\]",text)
        if not match or {a.strip() for a in match[1].split(",")} - permitted:
            raise RuntimeError("missing or unexpected kernel axiom report for "+name+": "+text)

def compile_modules(out,formal,mods,extra,limit,resume,source_dirs=(),geo_rss=4194304,geo_anon=1048576):
    exe=os.environ.get("LEAN") or shutil.which("lean")
    if not exe:
        local=HERE.parent/"lean-4.24.0-linux/bin/lean"
        if local.is_file():
            exe=str(local)
    if not exe or "version 4.24.0," not in subprocess.check_output([exe,"--version"],text=True,cwd=HERE):
        raise RuntimeError("Lean 4.24.0 is required")
    dirs=[out,*extra]
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,dirs)))
    for mod in mods:
        rel=Path(*mod.split(".")).with_suffix(".lean")
        root=next((d for d in [out,*source_dirs,formal,HERE] if (d/rel).is_file()),None)
        if root is None:
            raise RuntimeError("missing source: "+mod)
        source=root/rel
        output=out/rel.with_suffix(".olean")
        output.parent.mkdir(exist_ok=True,parents=True)
        audit=mod=="ArchiveNamedTrust"
        audit_log=out/"archive-axioms.txt"
        if resume and output.is_file() and (not audit or audit_log.is_file()):
            inputs=[source]
            for m in re.findall(r"^import ([\w.]+)$",source.read_text(),re.M):
                obj=Path(*m.split(".")).with_suffix(".olean")
                inputs.extend(next(([d/obj] for d in dirs if (d/obj).is_file()),[]))
            if output.stat().st_mtime_ns>=max(p.stat().st_mtime_ns for p in inputs):
                if audit:
                    verify_trust(audit_log.read_text())
                continue
        print(mod,flush=True)
        physical=audit or mod.endswith("Geometry") or mod in {"ArchiveRealizedTables","ArchiveNamedRealizations"}
        ceiling=geo_rss if physical else limit
        log=audit_log.open("w") if audit else None
        proc=subprocess.Popen([exe,"--root="+str(root),"-j1","-M",str(ceiling//1024),
             "-s","49152","-o",str(output),str(source)],env=env,cwd=HERE,stdout=log,stderr=subprocess.STDOUT if audit else None)
        while proc.poll() is None:
            try:
                stat=Path(f"/proc/{proc.pid}/status").read_text()
                rss=re.search(r"^VmRSS:\s+(\d+)",stat,re.M)
                anon=re.search(r"^RssAnon:\s+(\d+)",stat,re.M)
                if (rss and int(rss[1])>ceiling) or (physical and anon and int(anon[1])>geo_anon):
                    proc.terminate()
                    proc.wait()
                    fields=[line for line in stat.splitlines() if line.startswith(("VmRSS:","RssAnon:","RssFile:"))]
                    raise RuntimeError("RSS limit exceeded by "+mod+" ("+", ".join(fields)+")")
            except FileNotFoundError:
                pass
            time.sleep(.025)
        if log is not None:
            log.close()
        if proc.returncode:
            raise subprocess.CalledProcessError(proc.returncode,proc.args)
        if audit:
            report=audit_log.read_text()
            print(report.strip(),flush=True)
            verify_trust(report)


def main():
    pa=argparse.ArgumentParser(description=__doc__)
    pa.add_argument("--release",type=Path,required=True)
    pa.add_argument("--output",type=Path,required=True)
    pa.add_argument("--positive-dir",action="append",type=Path,default=[],
          help="optional explicit checked numerical module directories")
    pa.add_argument("--geometry-dir",action="append",type=Path,default=[],
           help="checked universal geometric proof directory; use lake env for mathlib")
    pa.add_argument("--named-register",action="store_true",help="also check literal Archive.records with its original case tags")
    pa.add_argument("--only-case",action="append",choices=CASES)
    pa.add_argument("--rss-kib",type=int,default=1180000)
    pa.add_argument("--geometry-rss-kib",type=int,default=4194304)
    pa.add_argument("--geometry-anon-kib",type=int,default=1048576)
    pa.add_argument("--resume",action="store_true")
    pa.add_argument("--only",help="regular expression over module names for a diagnostic build")
    args=pa.parse_args()
    rel=args.release.resolve()
    formal=rel/"source/formal"
    out=args.output.resolve()
    out.mkdir(exist_ok=True,parents=True)
    rt=(formal/"RuntimeData.lean").read_text()
    mods=["ArchivePositive","RuntimeData"]
    cases=args.only_case or ["p2_5","p1_4","p0_5",*[x for x in CASES if x not in BIG]]
    for name in cases:
        mods.extend(generate(out,formal,rel/"masks",name,rt))
    if set(cases)==set(CASES):
        mods.append(combined(out))
    if args.geometry_dir:
        mods.append("ArchivePositiveGeometry")
        mods.extend(geometry_case(out,name) for name in cases)
        if set(cases)==set(CASES):
            mods.append(combined(out,True))
    source_dirs=[]
    if args.named_register:
        if set(cases)!=set(CASES):
            raise ValueError("the literal tagged register covers all 15 tables")
        source_dirs.append(prepare_register(rel,out))
        rmods=[m for c in CASES for m in register_modules(out,source_dirs[-1],c)]
        mods.extend(["ArchiveCore","ArchiveFacts",*rmods,"RegisterTotals",
                     named_bridge(out,False)])
        if args.geometry_dir:
            mods.extend([named_bridge(out,True),trust_root(out)])
    if args.only:
        mods=[m for m in mods if re.search(args.only,m)]
    dirs=[rel/"kernel",*[d.resolve() for d in args.positive_dir]]
    if args.geometry_dir:
        dirs.extend(d.resolve() for d in args.geometry_dir)
        dirs.extend(Path(d) for d in os.environ.get("LEAN_PATH","").split(os.pathsep) if d)
    compile_modules(out,formal,mods,dirs,args.rss_kib,args.resume,source_dirs,args.geometry_rss_kib,args.geometry_anon_kib)
    if set(cases)==set(CASES) and args.named_register and args.geometry_dir and not args.only:
        sources={}
        for mod in mods:
            path=Path(*mod.split(".")).with_suffix(".lean")
            sources[str(path)]=next(d/path for d in [out,*source_dirs,formal,HERE] if (d/path).is_file())
        for name in BIG:
            key="Register/G"+name[1:]+".lean"
            sources["register-input/formal/"+key]=source_dirs[-1]/key
        for key in ("formal/register.py","formal/generate.py","audit_geometry.py","paper/witnesses.txt.xz"):
            sources["register-input/"+key]=source_dirs[-1].parent/key
        sources["archive_positive.py"]=Path(__file__)
        bundle=out/"archive-proof-sources"
        checks={}
        for key,source in sources.items():
            dest=bundle/key
            dest.parent.mkdir(exist_ok=True,parents=True)
            content=source.read_bytes()
            if key.endswith(".lean") and re.search(rb"\b(?:sorry|admit|axiom|native_decide|sorryAx|ofReduceBool|trustCompiler)\b",content):
                raise RuntimeError("untrusted token in checked source: "+key)
            if not dest.is_file() or dest.read_bytes()!=content:
                dest.write_bytes(content)
            checks[key]=hashlib.sha256(content).hexdigest()
        manifest="\n".join(f"{checks[name]}  {name}" for name in sorted(checks))+"\n"
        write(out/"archive-sources.sha256",manifest)
        print("Checked all 10242 original tagged records. Archive source manifest SHA-256",
              hashlib.sha256(manifest.encode()).hexdigest(),flush=True)


if __name__=="__main__":
    main()
