"""Replay the compact anchor packet's arithmetic in the pinned Lean kernel.

The ledger checks each reported transition's intersection with its supplied
per-field option-support mask, all four Horner rounds, and an inverse from
(case, minimum) to the named record's position. The supplied local labels
and support-table provenance are separate geometric obligations.
"""
from pathlib import Path
import argparse
import ast
import hashlib
import json
import lzma
import os
import re

from archive_positive import CASES, compile_modules

HERE=Path(__file__).resolve().parent
MOD=1<<64
PACKET="882eb0d06d0717636eb2c5af9e96d7c7114ce9487bdc5432cb4aef2b87d21096"
PRE="set_option maxHeartbeats 0\nset_option maxRecDepth 100000\nset_option Elab.async false\nnamespace Census.ArchiveAnchorArithmetic.Packet\n"
END="end Census.ArchiveAnchorArithmetic.Packet\n"


def tree(xs,fn):
    if len(xs)==1:
        return xs[0]
    k=len(xs)//2
    return fn(tree(xs[:k],fn),tree(xs[k:],fn))


def pages(values,width):
    assert all(0<=x<1<<width for x in values)
    return [sum(x<<(width*j) for j,x in enumerate(values[i:i+32])) for i in range(0,len(values),32)]


def dispatch(var, entries):
    """Balanced pure lookup. Large literal arrays reduce slowly in the kernel."""
    if not entries:
        return "0"
    if len(entries)==1:
        i,v=entries[0]
        return f"(if {var}=={i} then {v} else 0)"
    m=len(entries)//2
    return f"(if {var}<{entries[m][0]} then {dispatch(var,entries[:m])} else {dispatch(var,entries[m:])})"


def page_decls(name,values):
    groups=[values[i:i+32] for i in range(0,len(values),32)]
    defs=[f"def {name}Block{b} (x : Nat) : Nat := "+dispatch("x",list(enumerate(map(hex,vals))))
          for b,vals in enumerate(groups)]
    table=dispatch("b",[(b,f"({name}Block{b} (i%32))") for b in range(len(groups))])
    return "\n".join([*defs,f"def {name} (i : Nat) := let b:=i/32; {table}"])+"\n"



def inverse(keys):
    if len(set(keys))!=len(keys):
        raise ValueError("ambiguous minima")
    boxes=[[] for _ in range(1024)]
    for i,x in enumerate(keys):
        boxes[x%1024].append((x//1024,i))
    offsets=[]
    widths=[]
    lookup=[]
    for box in boxes:
        size=max(1,len(box))
        while len({q%size for q,_ in box})<len(box):
            size+=1
        offsets.append(len(lookup))
        widths.append(size)
        slots=[0]*size
        for q,i in box:
            slots[q%size]=i
        lookup.extend(slots)
    return [pages(offsets,18),pages(widths,12),pages(lookup,14)]


def stages(d,k,payload,goal):
    flags=[[payload>>(11*(i*k+j))&2047 for j in range(k)] for i in range(d)]
    if payload>>(11*d*k) or any(v%8>=d for s in flags for v in s):
        raise ValueError("invalid contracted transition")
    h=[]
    for targets in flags:
        x=0
        for v in targets:
            x=(65599*x+v//8)%MOD
        h.append(x)
    words=[sum(v<<(64*i) for i,v in enumerate(h))]
    for b in (1000003,16777619,1099511628211):
        new=[]
        for i,fs in enumerate(flags):
            x=h[i]
            for v in fs:
                x=(b*x+h[v%8])%MOD
            new.append(x)
        h=new
        words.append(sum(v<<(64*i) for i,v in enumerate(h)))
    if min(h)!=goal:
        raise ValueError("packet fourth minimum disagrees")
    return words


def generate(out, packet, shard):
    raw=lzma.decompress(packet.read_bytes())
    if hashlib.sha256(raw).hexdigest()!=PACKET:
        raise ValueError("unrecognized JSON payload")
    data=json.loads(raw)["cases"]
    masks=(HERE/"RuntimeData.lean").read_text()
    groups=[]
    keys=[]
    for name in CASES:
        case,sub=map(int,name[1:].split("_"))
        tag=16*case+sub
        source=data["p"+str(case)]["tables"][name]
        blocks=[(b,ast.literal_eval(x)) for b,x in re.findall(
            r"^def (m"+name[1:]+r"b\d+) : List Nat := (\[.*\])$",masks,re.M)]
        if len(source["records"])!=sum(len(ms) for _,ms in blocks):
            raise ValueError("record count disagrees")
        groups.append((name,tag,source,blocks))
        keys.extend(case*MOD+int(r[1],16) for r in source["records"])

    mods=["ArchiveAnchorArithmetic","ArchiveAnchorLedger","RuntimeData"]
    def save(mod,imports,body):
        text="".join("import "+m+"\n" for m in imports)+PRE+body+END
        path=out/(mod+".lean")
        if not path.is_file() or path.read_text()!=text:
            path.write_text(text)
        mods.append(mod)

    ids=inverse(keys)
    base="AnchorPacketIndex"
    save(base,["ArchiveAnchorLedger"],"".join(page_decls(s,x) for s,x in zip(("offsets","widths","positions"),ids))+
         "def idx : Index := ⟨offsets,widths,positions⟩\n")
    layoutmods=[]
    for name,tag,x,_ in groups:
        stem="L"+name[1:]
        bysite=x["supports"]
        ds="\n".join(f"def box{stem}_{q} (v : Nat) : Nat := "+dispatch("v",s) for q,s in bysite.items())
        starts=x["probeSites"]
        boxes=[(i,f"(box{stem}_{q} v)") for i,q in enumerate(v for row in starts for v in row)]
        ds+=(f"\ndef lay{stem} : Layout := ⟨{len(starts)},{len(starts[0])},fun i v => "+
             dispatch("i",boxes)+"⟩\n")
        mod="AnchorPacket"+stem
        save(mod,["ArchiveAnchorLedger"],ds)
        layoutmods.append(mod)
    lookup="AnchorPacketLookup"
    save(lookup,[base,*layoutmods],"def layout : Nat → Layout\n"+"".join(
        f"  | {tag} => layL{name[1:]}\n" for name,tag,_,_ in groups)+"  | _ => default\n")

    spans="AnchorPacketSpan"
    save(spans,["ArchiveAnchorLedger"],"""structure Span (L : Nat → Layout) (idx : Index) (n m : Nat) (xs : List Reading) : Prop where
  bounds : n+xs.length=m
  valid : chain L idx n xs=true

theorem joinSpan {L idx n k m xs ys} (u : Span L idx n k xs) (v : Span L idx k m ys) :
    Span L idx n m (xs++ys) := by
  constructor
  · rw [List.length_append,←Nat.add_assoc,u.bounds,v.bounds]
  · exact chain_join u.valid (by rw [u.bounds]; exact v.valid)
""")
    offset=0
    case_roots=[]
    for name,tag,x,blocks in groups:
        stem="T"+name[1:]
        pos=0
        d=len(x["roots"])
        k=len(x["probeSites"][0])
        merges=[]
        mergeNames=[]
        srcs=[]
        for block,ms in blocks:
            children=[]
            childmods=[]
            names=[]
            first=offset
            for j in range(0,len(ms),shard):
                labels=[]
                start=offset
                chunk=ms[j:j+shard]
                for m in chunk:
                    encoded,key=map(lambda s:int(s,16),x["records"][pos])
                    words=stages(d,k,encoded,key)
                    labels.append("⟨"+str(tag)+","+hex(m)+",⟨"+
                                  ",".join(map(hex,[encoded,*words,key]))+"⟩⟩")
                    pos+=1
                    offset+=1
                ns="row"+str(start)
                mod="AnchorPacketRows"+str(start)
                save(mod,[lookup],f"def {ns} : List Reading := ["+",".join(labels)+"]\n"+
                     f"theorem checked{start} : chain layout idx {start} {ns}=true := by decide +kernel\n")
                children.append(ns)
                childmods.append(mod)
                names.append("checked"+str(start))
            node="g"+str(first)
            mod="AnchorPacketBlock"+str(first)
            save(mod,[*childmods,"RuntimeData"],f"def {node} := "+
                 tree(children,lambda a,b:f"({a} ++ {b})")+"\n"+
                 f"theorem checkedG{first} : chain layout idx {first} {node}=true := "+
                 tree(names,lambda a,b:f"(chain_join {a} {b})")+"\n"+
                 f"theorem namesG{first} : {node}.map Reading.name = {block}.map (fun m => ({tag},m)) := by decide +kernel\n")
            merges.append(mod)
            mergeNames.append((node,"checkedG"+str(first),"namesG"+str(first)))
            srcs.append(block)
        group0=offset-pos
        mod="AnchorPacket"+stem
        func=lambda a,b:f"({a} ++ {b})"
        names=[v[0] for v in mergeNames]
        cs=[v[1] for v in mergeNames]
        ns=[v[2] for v in mergeNames]
        save(mod,merges,f"def {stem} := "+tree(names,func)+"\n"+
             f"theorem checked{stem} : chain layout idx {group0} {stem}=true := "+
             tree(cs,lambda a,b:f"(chain_join {a} {b})")+"\n"+
             f"theorem names{stem} : {stem}.map Reading.name=m{name[1:]}.map (fun m => ({tag},m)) := by\n"+
             f"  simp only [{stem},m{name[1:]},List.map_append,"+",".join(ns)+",List.append_assoc]\n")
        spanmod="AnchorPacketSpan"+stem
        save(spanmod,[mod,spans],f"theorem span{stem} : Span layout idx {group0} {offset} {stem} := ⟨by decide +kernel,checked{stem}⟩\n")
        case_roots.append((spanmod,stem))
    ns=[v[1] for v in case_roots]
    save("ArchiveAnchorPacketRoot",["RegisterTotals",*[v[0] for v in case_roots]],
         "def readings := "+tree(ns,lambda a,b:f"({a} ++ {b})")+"\n"+
         "theorem allSpan : Span layout idx 0 10242 readings := "+
         tree(["span"+n for n in ns],lambda a,b:f"(joinSpan {a} {b})")+"\n"+
         "theorem checked : chain layout idx 0 readings=true := allSpan.valid\n"+
         "theorem original : readings.map Reading.name=Census.Archive.records := by\n"+
         "  simp only [readings,Census.Archive.records,List.map_append,"+
           ",".join("names"+n for n in ns)+",List.append_assoc] <;> rfl\n"+
         "theorem size : readings.length=10242 := by simpa using (congrArg List.length original).trans Census.Archive.recordsLength\n"+
         "theorem unique : Function.Injective (fun i : Fin readings.length => (readings.get i).code) := code_injective checked\n"+
         "#print axioms original\n#print axioms unique\n")
    return mods


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--packet",type=Path,required=True)
    p.add_argument("--output",type=Path,required=True)
    p.add_argument("--archive-dir",type=Path,required=True)
    p.add_argument("--positive-kernel",type=Path,required=True)
    p.add_argument("--shard",type=int,default=4)
    p.add_argument("--rss-kib",type=int,default=1250000)
    p.add_argument("--only")
    p.add_argument("--rows",nargs=2,type=int,metavar=("FROM","TO"),help="run only leaf shards starting in the half-open original index interval (after bootstrap)")
    p.add_argument("--run",action="store_true")
    p.add_argument("--resume",action="store_true")
    args=p.parse_args()
    if args.shard<=0:
        p.error("shard size must be positive")
    out=args.output.resolve()
    out.mkdir(exist_ok=True,parents=True)
    mods=generate(out,args.packet,args.shard)
    if args.rows:
        low,high=args.rows
        if not 0<=low<high<=10242:
            p.error("--rows requires 0 <= FROM < TO <= 10242")
        mods=[m for m in mods if (hit:=re.fullmatch(r"AnchorPacketRows(\d+)",m)) and low<=int(hit[1])<high]
    if args.only:
        mods=[m for m in mods if re.search(args.only,m)]
    if args.run:
        compile_modules(out,HERE,mods,[args.archive_dir.resolve(),args.positive_kernel.resolve()],
                        args.rss_kib,args.resume)


if __name__=="__main__":
    main()
