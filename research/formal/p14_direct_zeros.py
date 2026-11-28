"""Turn a trimmed geometric UNSAT core into an original p1_4 branch-count theorem."""
import argparse
from pathlib import Path
import json
import lzma

from archive_positive import compile_modules, write
from p14_direct_subtrees import pages, packlists
from p25_original_check import joined


HERE=Path(__file__).resolve().parent


def emit(out, packet, original=None, prefix_size=32768):
    proof=json.loads(lzma.decompress(packet.read_bytes()))
    choices, initial, learned = (proof[k] for k in ("charts","initial","learned"))
    if len(choices)!=len(set(choices)) or not choices or any(i<0 or i>=414 for i in choices):
        raise ValueError("invalid zero seed")
    prefix="P14DirectImpossible"+"x".join(map(str,choices))
    if original is not None:
        prefix+="S"+str(prefix_size)
    ns="Census."+prefix
    seed=sum(1<<i for i in choices)
    first, count=len(initial), len(learned)
    if not first or not count: raise ValueError("empty certificate boundary")
    size=first+count
    rows=[p[0] for p in [*initial,*learned]]
    if rows[-1]: raise ValueError("final derivation is not empty")
    encode=lambda k: 2*(abs(k)-1)+int(k>0)
    clauses=[list(map(encode,c)) for c in rows]
    flags={"row":0,"clash":1,"path":2,"known":3,"assume":4}
    tags=[5*x+flags[tag] for _,tag,x in initial]
    if any(k<0 for k in tags):raise ValueError("negative tag")
    values=[];conflicts=[]
    for j,(cl,path) in enumerate(learned,first):
        dead=set(clauses[j]);active=[]
        for pos,ref in enumerate(path):
            if not 0<=ref<j:raise ValueError("reference outside earlier rows")
            live=set(clauses[ref])-dead
            if not live:
                if pos+1!=len(path):raise ValueError("unused final hints")
                conflicts.append(ref)
                break
            if len(live)!=1: raise ValueError("antecedent is not unit")
            u,=live
            active.append(1024*ref+u)
            dead.add(u^1)
        else:
            raise ValueError("no final clash")
        values.append(active)
    modules=[]
    def mod(suffix,imports,lines):
        name=prefix+suffix
        text="\n".join([*("import "+i for i in imports),"","namespace "+ns,
            "open BitRup BitRup.Lanes BitRup.Sparse TrivialMask TrivialChain.p1_4 DirectSeedRup",
            "set_option Elab.async false","set_option maxRecDepth 150000","set_option maxHeartbeats 0",
            "set_option exponentiation.threshold 8192",*lines,"end "+ns,""])
        write(out/(name+".lean"),text)
        modules.append(name)
        return name
    dependencies=["DirectSeedRup","P14RootZero","BitRupLanes"]
    if original is not None:
        dependencies.append("P14UpperOriginal"+str(prefix_size))
    defs=[];parts=[]
    def field(n,ss):
        parts.append(mod(n,dependencies,ss))
    if original is not None:
        from p25_original import ADJACENT,read_original
        bank=read_original(original,ADJACENT)
        if not 0<prefix_size<=len(bank): raise ValueError("unavailable original prefix")
        ids={a:i for i,(a,_,_) in enumerate(bank[:prefix_size])}
        refs=[ids.get(tuple(clause),prefix_size) for clause in clauses[:first]]
        print("original references",sum(i<prefix_size for i in refs),"of",first,flush=True)
        pages(defs,"ref",refs,field)
    pages(defs,"tag",tags,field);packlists(defs,"raw",clauses,field)
    pages(defs,"conflict",conflicts,field);packlists(defs,"units",values,field)
    defs += ["def known : List Nat := 0 :: DeadOptions.P14.options",
             "theorem absent (ids : List Nat) (h : ids ∈ fullSolutions p1_4) : ∀ i ∈ known, i ∉ ids := by",
             "  intro i hi","  rcases List.mem_cons.mp hi with rfl | rest",
             "  · exact P14RootZero.excludes h","  · exact DeadOptions.P14.excluded h i rest",
             "def source (i : Nat) : Source := let x := tag i / 5; match tag i % 5 with",
             "  | 0 => .geo (.row x) | 1 => .geo .clash | 2 => .geo (.polygon x)",
             "  | 3 => .absent x | _ => .required x",
             f"def checkInput (i : Nat) := checkSource p1_4 index known {seed} (raw i) (source i)",
             "def hints (j : Nat) : Step := ⟨units j,conflict j⟩",
             f"def numeric (i : Nat) := pass raw 1024 ({first}+i) (hints i)"]
    if original is not None:
        index=next(i for i,line in enumerate(defs) if line.startswith("def checkInput"))
        defs[index]=f"def checkInput (i : Nat) := if ref i < {prefix_size} then raw i == P14UpperChunks.original (ref i) else checkSource p1_4 index known {seed} (raw i) (source i)"
    base=mod("Data",dependencies+parts,defs)
    deps=[];join=[]
    for pred,nn,chunk in [("checkInput",first,8),("numeric",count,2)]:
        if pred=="checkInput":
            blocks=[(j,min(chunk,nn-j),pred+str(j)) for j in range(0,nn,chunk)]
            groups=[("B"+str(j),blocks[j:j+16]) for j in range(0,len(blocks),16)]
        else:
            # Large propagation clauses perform more literal tests than dozens
            # of short learned clauses. Bound both kernel goals and module size.
            cost=[max(1,sum(len(clauses[ref]) for ref in path)) for _,path in learned]
            blocks=[];groups=[];group=[];mass=0;j=0
            while j<nn:
                stop=j+1;weight=cost[j]
                while stop<nn and stop-j<8 and weight+cost[stop]<=230:
                    weight+=cost[stop];stop+=1
                if group and (mass+weight>1250 or len(group)>=24):
                    groups.append(("At"+str(group[0][0]),group))
                    group=[];mass=0
                block=(j,stop-j,pred+str(j))
                blocks.append(block);group.append(block);mass+=weight;j=stop
            if group:groups.append(("At"+str(group[0][0]),group))
        for suffix,group in groups:
            deps.append(mod(pred+suffix,[base],[
                f"theorem {h} : segment {pred} {a} {b} = true := by decide +kernel"
                for a,b,h in group]))
        lines,key=joined(pred,blocks,pred+"J")
        join+=lines+[f"theorem {pred}All : segment {pred} 0 {nn}=true := {key}"]
    joined_mod=mod("Joined",deps,join)
    final=[f"theorem impossible : count p1_4 {seed} = 0 := by",
           f"  apply DirectSeedRup.zero (n:={first}) (stop:={size}) (raw:=raw) (s:=source) (radix:=1024)",
           f"    (hints:=fun i => hints (i-{first})) cleanOptions good_p1_4 indexed absent",
           f"  · exact fun i hi => segment_at checkInput {first} i checkInputAll hi",
           f"  · intro i lo hi",
           f"    have h := segment_at numeric {count} (i-{first}) numericAll (by omega)",
           "    simpa only [numeric,Nat.add_sub_of_le lo] using h",
           f"  · exact {size-1}", "  · decide", "  · decide +kernel",
           "#print axioms impossible"]
    # Name the final index explicitly, so no metavariable may choose it from
    # the concrete empty-clause computation.
    final[2]=final[2]+f" (last:={size-1})"
    final.remove(f"  · exact {size-1}")
    if original is not None:
        final[1]=final[1].replace("DirectSeedRup.zero","DirectSeedRup.cited (ref:=ref)")
        final[2]+=" P14UpperChunks.original_valid_"+str(prefix_size)
    mod("",[joined_mod],final)
    return modules


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--packet",type=Path,required=True)
    p.add_argument("--work",type=Path,required=True)
    p.add_argument("--dependency",type=Path,action="append",default=[])
    p.add_argument("--original-packet",type=Path)
    p.add_argument("--original-prefix",type=int,default=32768)
    p.add_argument("--run",action="store_true");p.add_argument("--resume",action="store_true")
    a=p.parse_args()
    out=a.work.resolve();out.mkdir(exist_ok=True,parents=True)
    generated=emit(out,a.packet,a.original_packet,a.original_prefix)
    write(out/"p14-zero-modules.txt","\n".join(generated)+"\n")
    if a.run:
        compile_modules(out,HERE,["DirectSeedRup",*generated],[d.resolve() for d in a.dependency],970000,a.resume)
    print("zero-branch root",generated[-1],len(generated),"modules",flush=True)


if __name__=="__main__":main()
