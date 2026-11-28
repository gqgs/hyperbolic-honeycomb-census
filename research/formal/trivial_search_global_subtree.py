"""Generate an absolute-RUP-dictionary alignment proof for a named positive subtree.

Uses exactly the portable arithmetic archive. The expensive equality assertions
are Lean kernel computations against the canonical raw word bank.
"""
import argparse
import lzma
from pathlib import Path
import struct

from three_cap_positive import table_data
from trivial_search_forest import HEADER, K, require


def generate(archive, node, output, chunk=0, batch=6, bank_page=0, slim=False, chain_prefix=None):
    b=lzma.decompress(archive.read_bytes())
    magic,n,_,shape_bytes,_=HEADER.unpack_from(b)
    require(magic==b"PCFORE01" and 0 <= node<n,"invalid forest node")
    rows=table_data("p2_5")[-2]
    at=HEADER.size
    ops=[]
    parent=[None]*n
    for i in range(n):
        op=b[at]
        at+=1
        kids=[]
        if op:
            count=b[at]
            at+=1
            for _ in range(count):
                slot,ch=struct.unpack_from("<BI",b,at)
                at+=5
                require(ch<i and parent[ch] is None, "unexpected positive graph")
                parent[ch]=(i,rows[op-1][slot])
                kids.append((slot,ch))
        ops.append((op,kids))
    require(at==HEADER.size+shape_bytes,"malformed shape")
    def path(i):
        out=[]
        while parent[i] is not None:
            i,chart=parent[i]
            out.append(chart)
        return out
    sizes={}
    shape={}
    highest=-1
    stack=[node]
    component=set()
    while stack:
        i=stack.pop()
        component.add(i)
        op,children=ops[i]
        stack.extend(ch for _,ch in children)
        D=path(i)
        for j,w in enumerate(struct.unpack_from("<30Q",b,at+8*K*i)):
            src=(w>>6)%2**20-1
            if src>=0 and (op or rows[j][w%64] not in D):
                highest=max(highest,src)
    if chunk:
        return regions(node,output,chunk,batch,component,ops,path,highest,bank_page,slim,chain_prefix)
    decls=[]
    for i in sorted(component):
        op,kids=ops[i]
        if not op:
            text=f"(.leaf {i})"
            size=1
        else:
            size=0
            text=".nil"
            for j in reversed(range(len(kids))):
                slot,ch=kids[j]
                skip=slot-(kids[j-1][0] if j else -1)-1
                text=f"(.next (a:={sizes[ch]}) (b:={size}) {skip} {shape[ch]} {text})"
                size+=sizes[ch]
            text=f"(.split {i} {op-1} {text})"
        if len(text)>2500 and i!=node:
            decls.append(f"private def part{i} : Shape 30 {size} := {text}")
            text=f"part{i}"
        shape[i]=text
        sizes[i]=size
    page=max(bank_page,0,(highest-54960)//1024)
    limit=min(859057,54960+1024*(page+1))
    name=f"P{page:04}"
    module="P25BoundNode"+str(node)
    src=[f"import P25Shared{name}Data","import P25ForestUpper","import trivial_search_forest_align",
         f"namespace Census.TrivialForest.{module}","open TrivialMask P25SharedRup",
         "set_option maxHeartbeats 0","set_option maxRecDepth 100000","set_option Elab.async false",
         *decls,
         f"def shape : Shape 30 {sizes[node]} := {shape[node]}",
         f"def D : List Nat := {path(node)}",
         f"theorem agreement : shapeMatch P25.schema P25.word (P25SharedRup.word {name}.code) {limit} D shape=true := by decide +kernel",
         f"theorem upper (h : TrivialUpperTree.Universal p2_5 (table {name}.code) {limit}) : count p2_5 (mask D) ≤ {sizes[node]} :=",
         f"  upper_of_checked_dictionary good_p2_5 P25.schema P25.word D shape h (P25SharedRup.word_eq _) agreement",
         "#print axioms upper",f"end Census.TrivialForest.{module}",""]
    output.mkdir(exist_ok=True,parents=True)
    (output/(module+".lean")).write_text("\n".join(src))
    print(f"{module}: {len(component)} nodes, {sizes[node]} leaves, max global ID {highest}, raw page {name}")


def regions(node,output,chunk,batch,component,ops,path,highest,bank_page,slim,chain_prefix):
    require(chunk>=1 and batch>=1,"chunk and batch sizes must be positive")
    output.mkdir(exist_ok=True,parents=True)
    size,local={},{}
    cuts={node}
    for i in sorted(component):
        op,kids=ops[i]
        size[i]=sum(size[ch] for _,ch in kids) if op else 1
        free=1+sum(local[ch] for _,ch in kids)
        for _,ch in sorted(kids,key=lambda pair:-local[pair[1]]):
            if free<=chunk:
                break
            cuts.add(ch)
            free-=local[ch]
        local[i]=free
    page=max(bank_page,0,(highest-54960)//1024)
    limit=min(859057,54960+1024*(page+1))
    bank=f"P{page:04}"
    name=f"P25Canonical{node}K{chunk}"+("Slim" if slim else "")
    code=("RawSlim." if slim else "")+bank+".code"
    if slim and page!=785:
        raise ValueError("the compact canonical module is pinned to the complete bank")
    banks=([f"import P25ForestSlim{bank}Data","import BitRupShared"] if slim else [f"import P25Shared{bank}Data","import P25ForestUpper"])
    core="trivial_search_global_schema" if slim else "trivial_search_global_cut"
    schema="p25schema" if slim else "P25.schema"
    modules=[]
    parts=[]
    owners={}
    deps=set()
    def flush():
        mod=f"{name}Part{len(modules):04}"
        imp=modules[-1] if modules else core
        if chain_prefix is None or len(modules)<chain_prefix:
            dataimp=["import "+imp]+([] if modules else banks)
        else:
            dataimp=["import "+core,*banks,*("import "+m for m in sorted(deps))]
        text="\n".join(dataimp+[f"namespace Census.TrivialForest.{name}","open GlobalCut TrivialMask P25SharedRup",
                    "set_option maxRecDepth 100000","set_option maxHeartbeats 0","set_option Elab.async false",*parts,
                    f"end Census.TrivialForest.{name}",""])
        (output/(mod+".lean")).write_text(text)
        modules.append(mod)
        parts.clear()
        deps.clear()
    def region(i,root,holes):
        if i!=root and i in cuts:
            holes.append(i)
            return f"(.graft shape{i})"
        op,kids=ops[i]
        if not op:
            return f"(.leaf {i})"
        active=[region(ch,root,holes) for _,ch in kids]
        length=0
        entries=".nil"
        for j in reversed(range(len(kids))):
            slot,ch=kids[j]
            skip=slot-(kids[j-1][0] if j else -1)-1
            entries=f"(.next (a:={size[ch]}) (b:={length}) {skip} {active[j]} {entries})"
            length+=size[ch]
        return f"(.split {i} {op-1} {entries})"
    for i in sorted(cuts):
        holes=[]
        body=region(i,i,holes)
        mine=f"{name}Part{len(modules):04}"
        owners[i]=mine
        deps.update(owners[h] for h in holes if owners[h]!=mine)
        uses="True.intro"
        for ch in reversed(holes):
            uses=f"⟨ok{ch}, {uses}⟩"
        bits=f"(P25SharedRup.word {code})"
        parts.append(f"def D{i} : List Nat := {path(i)}\n"
            +f"def zone{i} : Region 30 {size[i]} := {body}\n"
            +f"def shape{i} := flatten zone{i}\n"
            +f"theorem ok{i} : shapeMatch {schema} P25.word {bits} {limit} D{i} shape{i}=true :=\n"
            +f"  resolve {schema} P25.word {bits} {limit} D{i} zone{i} (by decide +kernel) {uses}\n")
        if len(parts)>=batch and i!=node:
            flush()
    parts.append(f"theorem upper (h : TrivialUpperTree.Universal p2_5 (table {code}) {limit}) : "
        +f"count p2_5 (mask D{node}) ≤ {size[node]} :=\n"
        +f"  upper_of_checked_dictionary good_p2_5 {schema} P25.word D{node} shape{node} h "
        +f"(P25SharedRup.word_eq _) ok{node}\n#print axioms upper")
    flush()
    (output/(name+".modules")).write_text("\n".join(modules)+"\n")
    print(f"{name}: {len(component)} nodes, {size[node]} leaves, {len(cuts)} regions, "
          f"{len(modules)} modules, max global ID {highest}, raw page {bank}")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive",type=Path)
    parser.add_argument("node",type=int)
    parser.add_argument("output",type=Path)
    parser.add_argument("--chunk",type=int,default=0)
    parser.add_argument("--batch",type=int,default=6)
    parser.add_argument("--bank-page",type=int,default=0,choices=range(786),metavar="0..785")
    parser.add_argument("--slim",action="store_true")
    parser.add_argument("--chain-prefix",type=int,help="preserve this many legacy linear-import receipts, then import direct dependencies")
    a=parser.parse_args()
    generate(a.archive,a.node,a.output,a.chunk,a.batch,a.bank_page,a.slim,a.chain_prefix)
