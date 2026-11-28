"""Compile the projected p2_5 forest into symmetry-reduced, kernel-checked cuts."""
import argparse
import json
import lzma
import struct
from hashlib import sha256
from pathlib import Path

from p05_wide_symmetry import permutations
from three_cap_positive import table_data
from trivial_search_forest import HEADER

ROOT=Path(__file__).resolve().parent
ARCHIVE_SHA="082b8f975aa405adac5f48b2b0a02b326ec48686672dfd9990a8bfc5fdafea24"
GRAFT={13:"first",24862:"edge",24863:"main"}
GOALS=(36719,37883,41773)
LIMIT=457854


def read(archive):
    packed=archive.read_bytes()
    if sha256(packed).hexdigest()!=ARCHIVE_SHA:
        raise ValueError("unexpected forest SHA")
    data=lzma.decompress(packed)
    tag,n,leaves,ssize,nbytes=HEADER.unpack_from(data)
    if (tag,n,leaves,nbytes)!=(b"PCFORE01",51845,31912,n*240):
        raise ValueError("wrong forest header")
    rows=table_data("p2_5")[-2]
    ops=[];parents=[None]*n;sizes=[];off=HEADER.size
    for i in range(n):
        op=data[off];off+=1;kids=[]
        if op:
            length=data[off];off+=1
            for _ in range(length):
                k,ch=struct.unpack_from("<BI",data,off);off+=5
                if ch>=i or parents[ch] is not None:
                    raise ValueError("invalid postorder tree")
                parents[ch]=(i,rows[op-1][k]);kids.append((k,ch))
        ops.append((op,kids));sizes.append(sum(sizes[c] for _,c in kids) if kids else 1)
    if off!=HEADER.size+ssize:raise ValueError("shape length")
    paths=[]
    for i in range(n):
        d=[]
        while parents[i] is not None:
            i,k=parents[i];d.append(k)
        paths.append(d)
    return data,off,ops,sizes,paths


def equivariant(paths,sizes):
    ps=[tuple(c) for _,_,c in permutations(2,5,range(6))]
    words={ps[0]:()};todo=[ps[0]]
    for perm in todo:
        for k,bit in [(1,True),(2,False)]:
            new=tuple(ps[k][j] for j in perm)
            if new not in words:
                words[new]=words[perm]+(bit,);todo.append(new)
    if set(words)!=set(ps) or ps[0]!=tuple(range(366)):
        raise ValueError("wrong chart action")
    first={};target=[]
    for i,path in enumerate(paths):
        keys=[sum(1<<p[j] for j in set(path)) for p in ps]
        h,k=min(((first[m],k) for k,m in enumerate(keys) if m in first),default=(i,0))
        if sizes[h]!=sizes[i]:
            raise ValueError("transported branch capacities disagree")
        target.append((h,words[ps[k]])); first.setdefault(keys[0],i)
    return target


def generate(archive,out,chunk=8,batch=8):
    data,offset,ops,sizes,paths=read(archive);target=equivariant(paths,sizes)
    seen=set();links={};frontier=set();stack=list(GOALS);high=-1
    while stack:
        i=stack.pop()
        if i in seen:continue
        seen.add(i)
        if i in GRAFT:
            frontier.add(i);continue
        if i<24864 and i!=14:raise ValueError(f"missing canonical graft {i}")
        j,word=target[i]
        if j!=i:
            links[i]=(j,word);stack.append(j);continue
        for w in struct.unpack_from("<30Q",data,offset+240*i):
            high=max(high,(w>>6)%1048576-1)
        stack.extend(ch for _,ch in ops[i][1])
    if frontier!=set(GRAFT) or high>=LIMIT:raise ValueError("incorrect scope")
    cuts=set(GOALS)|frontier|set(links)|{j for j,_ in links.values()}
    local={}
    for i in sorted(seen):
        if i in links or i in frontier:
            local[i]=0;continue
        kids=[ch for _,ch in ops[i][1]];free=1+sum(local[ch] for ch in kids if ch not in cuts)
        for ch in sorted(kids,key=lambda j:-local[j]):
            if free<=chunk:break
            if ch not in cuts:cuts.add(ch);free-=local[ch]
        if free>chunk:raise ValueError("cut width")
        local[i]=free
    out.mkdir(parents=True,exist_ok=True)
    def put(name,imports,lines):
        (out/(name+".lean")).write_text("\n".join([*("import "+m for m in sorted(set(imports))),
            "namespace Census.TrivialForest.P25Sparse","open GlobalCut TrivialMask",
            "set_option maxRecDepth 100000","set_option maxHeartbeats 0","set_option Elab.async false",*lines,
            "end Census.TrivialForest.P25Sparse",""]))
    def region(i,root,holes):
        if i!=root and i in cuts:
            holes.append(i);return f"(.graft (SparseCut.token (0 : Fin 30) {sizes[i]}))"
        op,kids=ops[i]
        if not op:return f"(.leaf {i})"
        sub=[region(ch,root,holes) for _,ch in kids]
        tail=".nil";n=0
        for k in reversed(range(len(kids))):
            slot,ch=kids[k];skip=slot-(kids[k-1][0] if k else -1)-1
            tail=f"(.next (a:={sizes[ch]}) (b:={n}) {skip} {sub[k]} {tail})";n+=sizes[ch]
        return f"(.split {i} {op-1} {tail})"
    modules=[];numeric=[];owners={}
    def bools(w):return "["+",".join("true" if k else "false" for k in w)+"]"
    roots=sorted(cuts);nregions=0
    for page,lo in enumerate(range(0,len(roots),batch)):
        nums=[];proofs=[];deps=set();name=f"P25SparseS{page:03}";num=name+"Checks"
        for i in roots[lo:lo+batch]:
            nums.append(f"def D{i} : List Nat := {paths[i]}")
            head=f"theorem b{i} (V : Signed) (G : Grafts) : count p2_5 (mask D{i}) ≤ {sizes[i]} :="
            owners[i]=name
            if i in frontier:proofs.extend([head,"  G."+GRAFT[i]])
            elif i in links:
                j,w=links[i];deps.add(owners[j])
                proofs.extend([head,f"  Nat.le_trans (P25SeedSym.replace {bools(w)} D{i} D{j} (by decide +kernel)) (b{j} V G)"])
            else:
                holes=[];body=region(i,i,holes);nregions+=1
                nums.extend([f"def z{i} : Region 30 {sizes[i]} := {body}",
                    f"theorem numeric{i} : check p25schema P25.word packed lastId D{i} z{i}=true := by decide +kernel"])
                hyps="True.intro"
                for h in reversed(holes):
                    deps.add(owners[h]);hyps=f"⟨b{h} V G,{hyps}⟩"
                proofs.extend([head,f"  local_bound D{i} z{i} V numeric{i} ({hyps})"])
        put(num,["P25SparseBase"],nums)
        put(name,[num,"P25SeedWords",*(deps-{name})],proofs)
        numeric.append(num);modules.extend([num,name])
    final="P25SparseRoot"
    put(final,["P25SeedRoot",*(owners[i] for i in GOALS)],[
        "private theorem arithmetic {a b c : Nat} (A : a≤24484) (B : b≤448) (C : c≤2028) :",
        "    a+3*b+3*c ≤ 31912 := by omega",
        "theorem upper (V : Signed) (G : Grafts) : (fullSolutions p2_5).length ≤ 31912 :=",
        "  Nat.le_trans (Nat.le_of_eq (P25SeedSym.raw_three_inside G.zero))",
        "    (arithmetic (b36719 V G) (b37883 V G) (b41773 V G))","#print axioms upper"])
    modules.append(final)
    for dest,names in [("P25Sparse.numeric",numeric),("P25Sparse.modules",modules)]:
        (out/dest).write_text("\n".join(names)+"\n")
    print(json.dumps(dict(reached=len(seen),grafts=sorted(frontier),orbit_steps=len(links),
          local_regions=nregions,local_node_evaluations=len(seen)-len(links)-len(frontier),
          pages=len(numeric),max_id=high),sort_keys=True))


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("output",type=Path);p.add_argument("--forest",type=Path,default=ROOT/"p25_forest.xz")
    a=p.parse_args();generate(a.forest,a.output)
