"""Emit kernel-replayable masks, original geometry and count bounds from a minimized RUP packet.

Packets may be produced with p05_c3_cadical.py (full blockers) followed by
p05_c3_minrup.py. This verifier treats all proposed keys and proof steps as untrusted.
"""
import argparse
import fcntl
from hashlib import sha256
import json
import lzma
import os
from pathlib import Path
from bit_rup_shared import packfun, tree
from p05_chart1_reduction import HERE, checked, environment
from p25_original_check import joined
from three_cap_positive import table_data


def mask(xs):
    z=0
    for i in xs: z |= 1 << i
    return z


def encode(xs, width):
    if len(xs)>=256 or any(not 0<=x<1<<width for x in xs):
        raise ValueError("packed digit out of range")
    return len(xs) + (sum(v << (width*i) for i,v in enumerate(xs)) << 8)


def generation(doc,out):
    (final,seed),=doc["goals"]
    data=doc["rows"]
    h=next(i for i,(tag,c) in enumerate(data) if tag[0]=="rup")
    if final!=len(data)-1 or data[-1][1]!=[2*i for i in seed]:
        raise ValueError("expected a single final negative seed")
    prefix="P05F"+"x".join(map(str,seed)); ns="Census.P05Chart1."+prefix
    order=[];deps={}
    def emit(suffix,imports,lines):
        m=prefix+suffix; order.append(m);deps[m]=imports
        s="\n".join([*("import "+v for v in imports),"namespace "+ns,
            "open TrivialMask BitRup BitRup.Lanes FiberComplement", "open TrivialCompact (Hint)",
            "set_option maxRecDepth 80000","set_option maxHeartbeats 0","set_option Elab.async false",
            "set_option exponentiation.threshold 8192",*lines,"end "+ns,""])
        p=out/(m+".lean")
        if not p.exists() or p.read_text()!=s: p.write_text(s)
        return m
    def field(label,values,span=1024,chunk=8):
        parts=[];names=[]
        for a in range(0,len(values),span):
            local=label+str(a);parts.append(emit(local,["P05Chart1Fiber"],packfun(local,values[a:a+span],chunk)))
            names.append(f"{local} (i%{span})")
        if not names: raise ValueError("empty data field")
        return emit(label,parts,[f"def {label} (i : Nat) := "+tree(names,f"(i/{span})")])
    keym=sorted({hint[1] for hint,c in data[:h] if hint[0]=="forbidden"})
    if not keym:raise ValueError("no complementary key")
    inds={m:i for i,m in enumerate(keym)}
    keys=field("keyCode",[encode([j for j in range(v.bit_length()) if v>>j&1],10) for v in keym])
    words=field("word",[mask(c) for _,c in data])
    raw=field("rawCode",[encode(c,11) for _,c in data[:h]])
    def tagcode(t):
        if t[0]=="row":return 4*t[1]
        if t[0]=="clash":return 1
        if t[0]=="path":return 4*t[1]+2
        if t[0]=="forbidden":return 4*inds[t[1]]+3
        raise ValueError(f"unsupported source {t}")
    kinds=field("tagCode",[tagcode(t) for t,c in data[:h]],4096,32)
    rows=list(map(mask,table_data("p0_5")[-2])); size=len(keym);F="Census.P05Chart1.Fiber"
    defs=emit("Data",[keys,words,raw,kinds],[
        "def keys (i : Nat) := let d:=keyCode i; digits 1024 (d%256) (d/256)",
        "def raw (i : Nat) := let d:=rawCode i; digits 2048 (d%256) (d/256)",
        "def hint (i : Nat) : Hint := let d:=tagCode i; match d%4 with",
        "  | 0 => .row (d/4) | 1 => .clash | 2 => .polygon (d/4) | _ => .blocker (d/4)",
        "def rows : List Nat := ["+",".join(map(hex,rows))+"]",
        "theorem originalRows : rows=p0_5.rows.map mask := by decide +kernel",
        f"def actual := {F}.sourceTest keys {size} word raw hint",
        "def meets (i : Nat) := DirectTreeUpper.hits rows (mask (keys i))"])
    def cert(label,pred,mod,start,stop,chunk=16,page=256):
        ranges=[];parts=[]
        for a in range(start,stop,page):
            logs=[];loc=[]
            for j in range(a,min(a+page,stop),chunk):
                n=min(chunk,min(a+page,stop)-j); name=label+str(j)
                logs.append(f"private theorem {name} : segment {pred} {j} {n}=true := by decide +kernel")
                loc.append((j,n,name))
            inner,th=joined(pred,loc,label+"L");logs.extend(inner)
            pub=f"{label}P{a}";N=min(page,stop-a)
            logs.append(f"theorem {pub} : segment {pred} {a} {N}=true := {th}")
            parts.append(emit(pub,[mod],logs));ranges.append((a,N,pub))
        logs,th=joined(pred,ranges,label+"J")
        logs.extend([f"theorem {label}At (i : Nat) (lo : {start}≤i) (hi : i<{stop}) : {pred} i=true :=",
            f"  P25UpperChunks.checkedAt {pred} {start} {stop-start} i lo hi {th}"])
        return emit(label,["BitRupAbsolute",*parts],logs)
    cover=cert("Hits","meets",defs,0,size,16,256)
    origins=cert("Origins","actual",defs,0,h,8,128)
    intervals=[];proofMods=[];width=11+(len(data)-1).bit_length()
    for a in range(h,len(data),192):
        page=data[a:a+192];tag=str(a)
        cs=packfun("payload"+tag,[sum(((k<<11)|lit) << (width*t) for t,(k,lit) in enumerate(hint[1]))
                                   for hint,_ in page],2)
        if any(len(hint[1])>=2048 for hint,_ in page):raise ValueError("witness too long")
        cs+=packfun("shape"+tag,[len(hint[1])+(hint[2]<<11) for hint,_ in page],8)
        cs.extend([f"def w{tag} (i : Nat) : Step := let j:=i-{a}; let d:=shape{tag} j;",
                   f"  ⟨digits {1<<width} (d%2048) (payload{tag} j), d/2048⟩",
                   f"def t{tag} (i : Nat) := BitRup.pass word 11 i (w{tag} i)"])
        bounds=[];pred="t"+tag
        for j in range(a,a+len(page),8):
            n=min(8,a+len(page)-j); name=f"b{j}"
            cs.append(f"private theorem {name} : segment {pred} {j} {n}=true := by decide +kernel")
            bounds.append((j,n,name))
        sub,th=joined(pred,bounds,"U"+tag);cs+=sub
        cs+=[f"theorem result{tag} (i : Nat) (lo : {a}≤i) (hi : i<{a+len(page)}) : ∃ w, BitRup.pass word 11 i w=true :=",
             f"  ⟨w{tag} i,P25UpperChunks.checkedAt {pred} {a} {len(page)} i lo hi {th}⟩"]
        proofMods.append(emit("Step"+tag,[words,"BitRupAbsolute"],cs));intervals.append((a,a+len(page)))
    def combine(v):
        if len(v)==1: return [f"exact result{v[0][0]} i lb ub"]
        cut=len(v)//2;k=v[cut][0]
        return [f"by_cases t : i < {k}","· have ub := t",*("  "+s for s in combine(v[:cut])),
                "· have lb := Nat.le_of_not_gt t",*("  "+s for s in combine(v[cut:]))]
    result=emit("Upper",[cover,origins,*proofMods],[
        f"theorem originalUpper : count p0_5 (mask {seed}) ≤ {size} := by",
        f"  apply {F}.upper {seed} {size} keys rows originalRows (fun i h => HitsAt i (Nat.zero_le _) h)",
        f"    word raw hint {h} {final} (fun i h => OriginsAt i (Nat.zero_le _) h) _ (by decide +kernel)",
        f"  intro i lb last; have ub : i < {final+1} := Nat.lt_succ_of_le last",*("  "+s for s in combine(intervals)),
        "#print axioms originalUpper"])
    return order,deps,result


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("packet",type=Path);p.add_argument("out",type=Path)
    p.add_argument("--exact",action="store_true",help="join the full side upper with P05CentralLower.side_lower")
    p.add_argument("--run",action="store_true");p.add_argument("--resume",action="store_true")
    p.add_argument("--lean",type=Path,default=HERE.parent/"lean-4.24.0-linux/bin/lean")
    p.add_argument("--stage",choices=["all","data","numbers","sources","source-pages"],default="all")
    p.add_argument("--part",default="0/1",help="source-pages residue/number of lanes")
    p.add_argument("--reverse",action="store_true",help="verify selected geometric pages in descending order")
    p.add_argument("--bridge",type=Path,default=HERE/".p05-chart1/fresh")
    p.add_argument("--dependency",type=Path,action="append",default=[],help="additional checked Lean import directory")
    a=p.parse_args();out=a.out.resolve();out.mkdir(exist_ok=True,parents=True)
    packet=a.packet.read_bytes(); doc=json.loads(lzma.decompress(packet))
    if a.exact and (not a.run or a.stage!="all" or doc["goals"][-1][1]!=[1,347,351,51]):
        p.error("--exact requires the full side packet and --run --stage all")
    mods,deps,last=generation(doc,out)
    print("packet",sha256(packet).hexdigest(),"modules",len(mods),"terminal",last,flush=True)
    if not a.run:return
    env=environment(a.bridge.resolve())
    bridge=a.bridge.resolve();bridge.mkdir(exist_ok=True,parents=True)
    d=[out,*[x.resolve() for x in a.dependency],HERE/".p14-fiber-complement",HERE/".direct-upper-leaves"]
    env["LEAN_PATH"]=os.pathsep.join(map(str,d))+os.pathsep+env["LEAN_PATH"]
    obj=bridge/"P05Chart1Fiber.olean"
    if not a.resume or not obj.exists() or obj.stat().st_mtime_ns<(HERE/"P05Chart1Fiber.lean").stat().st_mtime_ns:
        checked(a.lean.resolve(),HERE,"P05Chart1Fiber",bridge,env)
    if a.stage=="data":
        mods=mods[:next(i for i,m in enumerate(mods) if m.endswith("OriginsP0"))]
    if a.stage=="source-pages":
        import re
        try: lane,lanes=map(int,a.part.split("/"))
        except ValueError: p.error("--part requires residue/number")
        if not 0<=lane<lanes: p.error("invalid source-page partition")
        orig=next(i for i,m in enumerate(mods) if m.endswith("OriginsP0"))
        pages=[m for m in mods[orig:] if (r:=re.search(r"OriginsP([0-9]+)$",m)) and (int(r[1])//128)%lanes==lane]
        mods=mods[:orig]+(list(reversed(pages)) if a.reverse else pages)
    elif a.part!="0/1" or a.reverse:
        p.error("--part and --reverse apply to --stage source-pages")
    for m in mods:
        if a.stage=="numbers" and not any(x in m for x in ["word","Step"]):continue
        if a.stage=="sources" and any(x in m for x in ["Step","Upper"]):continue
        # Complementary source and arithmetic invocations can share these objects.
        # Recheck freshness after taking each lock, including imported local data.
        with (out/(m+".lock")).open("a") as guard:
            fcntl.flock(guard,fcntl.LOCK_EX)
            obj=out/(m+".olean")
            if a.resume and obj.exists() and obj.stat().st_mtime_ns>=(out/(m+".lean")).stat().st_mtime_ns and all(not (out/(x+".olean")).exists() or (out/(x+".olean")).stat().st_mtime_ns<=obj.stat().st_mtime_ns for x in deps[m]):continue
            checked(a.lean.resolve(),out,m,out,env)
    if a.exact:
        env["LEAN_PATH"]=str(HERE/".p05-central-join")+os.pathsep+env["LEAN_PATH"]
        checked(a.lean.resolve(),HERE,"P05Chart1SideExact",out,env)


if __name__=="__main__": main()
