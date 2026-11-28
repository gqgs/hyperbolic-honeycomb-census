"""Extract a prior-closed, genuinely branched Lean example from the complete p2_5 upper packet.

The release sample stores only the actual input facts, LRAT dependency rows and
arithmetic nodes selected below. All counts are reconstructed by Lean.
"""
from argparse import ArgumentParser
from array import array
from hashlib import sha256
import heapq
import json
import lzma
from pathlib import Path

from three_cap_positive import HERE, table_data
from trivial_search_check_upper import input_bytes
from trivial_search_trim_upper import Reader, roots

PACKET=HERE/"trivial_search_tree_sample.json.xz"


def extract(directory):
    path=directory/"p2_5"
    bases=[]
    with lzma.open(str(path)+".inputs.xz","rt") as stream:
        for line in stream:
            r,tag,hint=json.loads(line)
            bases.append(([2*(abs(i)-1)+int(i>0) for i in r],tag,hint))
    nb=len(bases)
    rup=Reader(input_bytes(Path(str(path)+".rup")),b"CRUP1")
    at=array('I');cost=array('I',[1])*nb
    while rup.pos<len(rup.data):
        at.append(rup.pos)
        rup.seq()
        refs=rup.seq()
        cost.append(min(1000000,1+sum(cost[k] for k in refs)))
    rows=table_data("p2_5")[-2]
    arith=Reader(input_bytes(Path(str(path)+".tree")),b"CROW1")
    nodes=[]
    candidates=[]
    while arith.pos<len(arith.data):
        data=roots(arith,rows)
        tag,seed,row,children=data
        j=len(nodes)
        nodes.append(data)
        if tag!=1:continue
        subs=[x for mode,x in children if mode==1]
        if len(subs)<2 or any(nodes[x][0] for x in subs):continue
        refs={x for mode,x in children if mode==0}
        for x in subs:
            refs.update(k-1 for _,k in nodes[x][3] if k)
        score=sum(cost[k] for k in refs)
        heapq.heappush(candidates,(-score,j))
        if len(candidates)>80:heapq.heappop(candidates)
    best=None
    for _,j in candidates:
        ns=sorted([x for mode,x in nodes[j][3] if mode==1]+[j])
        use=set()
        for k in ns:
            tag,_,_,cs=nodes[k]
            if tag:use.update(x for mode,x in cs if mode==0)
            else:use.update(x-1 for _,x in cs if x)
        queue=list(use)
        while queue:
            x=queue.pop()
            if x<nb:continue
            rup.pos=at[x-nb];rup.seq()
            for anc in rup.seq():
                if anc not in use:use.add(anc);queue.append(anc)
        key=(len(use),j)
        if best is None or key<best[0]:best=key,ns,sorted(use)
    if not best:raise ValueError("no true split with two terminal child witnesses")
    (_,j),ns,ids=best
    remap={v:k for k,v in enumerate(ids)}
    nodemap={v:k for k,v in enumerate(ns)}
    initial=[];derived=[]
    for k in ids:
        if k<nb:
            cl,tag,h=bases[k]
            initial.append([k,cl,tag,h])
        else:
            rup.pos=at[k-nb]
            derived.append([k,rup.seq(),[remap[i] for i in rup.seq()]])
    tree=[]
    for i in ns:
        tag,seed,r,cs=nodes[i]
        if tag:
            children=[[op,(nodemap if op else remap)[x]] for op,x in cs]
        else:children=[[q,remap[x-1]+1 if x else 0] for q,x in cs]
        tree.append([i,tag,seed,r,children])
    return dict(original_root=j,initial=initial,derived=derived,tree=tree)


def lean_list(xs):return "["+",".join(map(str,xs))+"]"


def table(name,kind,rows,default):
    return (f"private def {name}Data : Array ({kind}) := #[\n  "+",\n  ".join(rows)+"]\n"
            f"def {name} (j : Nat) : {kind} := ({name}Data[j]?).getD {default}")


def emit(doc):
    raw=[]; masks=[];hints=[];steps=[];bounds=[];nodes=[]
    for _,cl,tag,k in doc["initial"]:
        raw.append(lean_list(cl));masks.append(sum(1<<x for x in set(cl)))
        hints.append({"row":f".row {k}","clash":".clash","path":f".polygon {k}"}[tag])
    first=len(raw)
    for _,cl,refs in doc["derived"]:
        raw.append(lean_list(cl)); target=sum(1<<x for x in set(cl));masks.append(target)
        dead=target; packed=[]
        for j in refs[:-1]:
            live=masks[j]&~dead
            if live.bit_count()!=1:raise ValueError("nonunit chart consequence")
            unit=live.bit_length()-1;packed.append(1024*j+unit);dead|=1<<(unit^1)
        if masks[refs[-1]]&~dead:raise ValueError("unsupported final conflict")
        steps.append("⟨"+lean_list(packed)+","+str(refs[-1])+"⟩")
    for _,tag,seed,r,cs in doc["tree"]:
        m=sum(1<<i for i in set(seed))
        if tag:
            op=f".split {r} "+lean_list((".prior " if kind else ".exclude ")+str(i) for kind,i in cs)
            b=sum(bounds[i] for kind,i in cs if kind)
        else:
            op=".finish "+lean_list(f"⟨{i},{ref}⟩" for i,ref in cs);b=1
        nodes.append(f"⟨{m},{b},{op}⟩");bounds.append(b)
    settings=["set_option Elab.async false","set_option maxHeartbeats 0","set_option maxRecDepth 100000"]
    ns="Census.TrivialUpperTree.P25Sample"
    start=["namespace "+ns,"open TrivialMask BitRup.Sparse TrivialChain.p2_5"]+settings
    end=["end "+ns,""]
    root="trivial_search_tree_sample"
    header=["import trivial_search_tree","import trivial_search_p2_5","import TrivialMaskTables"]+start
    header += [table("row","List Nat",raw,"[]"),table("hint","TrivialCompact.Hint",hints,".clash"),
               table("proof","BitRup.Step",steps,"⟨[],0⟩"),table("node","Node",nodes,"⟨0,0,.finish []⟩"),
               f"def baseOK (j : Nat) := TrivialCompact.check problem index (fun _ => 0) 0 (row j) (hint j)",
               f"def learnedOK (j : Nat) := BitRup.Sparse.pass row 1024 (j+{first}) (proof j)"]
    files={root+"_data.lean":"\n".join(header+end)}
    def checks(label,total):
        roots=[]
        for j in range(0,total,40):
            part=root+f"_{label}{j//40:02d}"
            ls=["import "+root+"_data"]+start
            todo=[]
            for i in range(j,min(total,j+40),2):
                t=min(2,total-i)
                decl=f"{label}_{i}_{t}"
                ls.append(f"theorem {decl} : TrivialCompact.segment {label}OK {i} {t}=true := by decide +kernel")
                todo.append((i,t,decl))
            roots.append((part,join(label,todo,ls)))
            files[part+".lean"]="\n".join(ls+end)
        return roots
    def join(label,terms,ls):
        while len(terms)>1:
            nxt=[]
            for i in range(0,len(terms),2):
                if i+1==len(terms):nxt.append(terms[i]);continue
                lo,a,left=terms[i]
                _,b,right=terms[i+1]
                decl=f"{label}_{lo}_{a+b}"
                ls += [f"theorem {decl} : TrivialCompact.segment {label}OK {lo} {a+b}=true :=",
                       f"  @TrivialCompact.segment_join {label}OK {lo} {a} {b} {left} {right}"]
                nxt.append((lo,a+b,decl))
            terms=nxt
        return terms[0]
    one=checks("base",first);two=checks("learned",len(steps))
    top=["import "+n for n,_ in one+two]+start
    _,_,base_root=join("base",[v for _,v in one],top)
    _,_,rup_root=join("learned",[v for _,v in two],top)
    n=len(raw);l=len(nodes);s=sum(1<<i for i in doc["tree"][-1][2])
    top += [f"theorem originalClauses : Universal problem row {first} := by",
            "  intro ids sol j hj",
            f"  have ok : baseOK j=true := by simpa using List.all_eq_true.mp {base_root} j (List.mem_range.mpr hj)",
            "  exact TrivialCompact.clause_sound problem cleanOptions good_p2_5 index indexed _ 0 ids sol",
            "    (fun k hk => False.elim (by omega)) (row j) (hint j) ok",
            f"theorem allClauses : Universal problem row {n} := by",
            f"  apply clauses_of_RUP (base := 1024) (steps := fun j => proof (j-{first})) originalClauses",
            "  intro i lo hi",
            f"  have run := List.all_eq_true.mp {rup_root} (i-{first}) (List.mem_range.mpr (by omega))",
            f"  simpa [learnedOK,show i-{first}+{first}=i by omega] using run",
            f"theorem checks : TrivialCompact.segment (check problem row {n} node) 0 {l}=true := by decide +kernel",
            f"theorem upper : count problem {s} ≤ {bounds[-1]} := by",
            f"  apply sound good_p2_5 allClauses node {l} _ {l-1} (by decide)",
            "  intro j hj",
            "  simpa using List.all_eq_true.mp checks j (List.mem_range.mpr hj)",
            "#print axioms upper"]
    files[root+".lean"]="\n".join(top+end)
    return files


if __name__=="__main__":
    p=ArgumentParser(description=__doc__)
    p.add_argument("--extract",type=Path)
    p.add_argument("--check",action="store_true")
    a=p.parse_args()
    if a.extract:
        doc=extract(a.extract)
        PACKET.write_bytes(lzma.compress(json.dumps(doc,sort_keys=True,separators=(",",":")).encode()+b"\n"))
    else:doc=json.loads(lzma.decompress(PACKET.read_bytes()))
    files=emit(doc)
    for name,contents in files.items():
        path=HERE/name
        if a.check:
            if path.read_text()!=contents:raise ValueError("stale "+name)
        else:path.write_text(contents)
    print("source node",doc["original_root"],"inputs",len(doc["initial"]),"RUP clauses",len(doc["derived"]),
          "row nodes",len(doc["tree"]),"modules",len(files),"SHA256",sha256(PACKET.read_bytes()).hexdigest(),flush=True)
