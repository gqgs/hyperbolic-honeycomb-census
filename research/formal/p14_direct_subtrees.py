"""Replay addressed branches of the pinned unblocked p1_4 row tree in Lean.

Each address is a sequence of original option IDs, not a list of accepted
masks. A terminal needs one chart in every row for an upper bound on the
number of original selectors. All arithmetic bounds are candidate values
until Lean verifies the geometric omissions and the whole row addition.
"""
import argparse
from hashlib import sha256
import lzma
from pathlib import Path
from itertools import combinations

from archive_positive import compile_modules
from direct_upper_tables import TABLES
from p14_direct_anchor import proof, rebuild_hints
from p05_upper_python import Geometry
from three_cap_positive import table_data

HERE = Path(__file__).resolve().parent
TABLE = "p1_4"
PRE = ["set_option maxHeartbeats 0", "set_option maxRecDepth 100000",
       "set_option exponentiation.threshold 4096", "set_option Elab.async false"]
OPEN = "open DirectGeometry DirectTreeUpper TrivialMask BitRup TrivialChain.p1_4"

def scan():
    packed=(HERE/"direct_upper_p1_4.bin.xz").read_bytes()
    if sha256(packed).hexdigest()!=TABLES[TABLE][1]:
        raise ValueError("unexpected original direct packet")
    binary=lzma.decompress(packed)
    rows=table_data(TABLE)[-2]
    pos=0
    def read():
        nonlocal pos
        start=pos
        r=binary[pos]
        pos+=1
        if r==len(rows):
            return start,pos,1,1,{},r
        row=rows[r]
        width=(len(row)+7)//8
        live=int.from_bytes(binary[pos:pos+width],"little")
        pos+=width
        if live>>len(row):
            raise ValueError("unknown child")
        children={i:read() for j,i in enumerate(row) if live>>j&1}
        return start,pos,sum(t[2] for t in children.values()),1+sum(t[3] for t in children.values()),children,r
    root=read()
    if pos!=len(binary):
        raise ValueError("trailing packet data")
    return binary,rows,root

def visit(root,path):
    for i in path:
        root=root[4][i]
    return root

def restrict(rows,root,geo,opts):
    """Restrict the published tree by original option assumptions.

    Rows already decided by the stronger seed can be bypassed. At every
    other row, independently check each potentially live original option.
    The Lean certificate subsequently rechecks every row of the result.
    """
    state=geo.root
    for i in opts:
        state=geo.add(state,i,geo.pairs)
        if state is None:
            raise ValueError("inconsistent starting seed")
    def go(node,st):
        r=node[5]
        if r==len(rows):
            return bytes([r]),1,1
        k=st[0]&geo.row_masks[r]
        if k:
            if k.bit_count()!=1:
                raise ValueError("row is not exclusive")
            return go(node[4][k.bit_length()-1],st)
        live=0; parts=[]; nodes=1; mass=0
        for j,i in enumerate(rows[r]):
            t=geo.add(st,i,geo.pairs)
            if t is not None:
                if i not in node[4]:
                    raise ValueError("stronger closure disagrees with published tree")
                part,ct,z=go(node[4][i],t);nodes+=ct;mass+=z
                live|=1<<j;parts.append(part)
        return bytes([r])+live.to_bytes((len(rows[r])+7)//8,"little")+b"".join(parts),nodes,mass
    return go(root,state)

def balanced(xs,fn):
    if len(xs)==1:
        return xs[0]
    k=len(xs)//2
    return fn(balanced(xs[:k],fn),balanced(xs[k:],fn))

def pages(lines,name,items,shard=None):
    # Kernel numeral literals keep the on-disk proof objects compact. A
    # lookup reduces a logarithmic page dispatch and two Nat primitives.
    if not items:
        lines.append(f"def {name} (_ : Nat) : Nat := 0")
        return
    width=max(1,max(items).bit_length())
    per=max(2,min(128,8192//width))
    data=[sum(v<<(width*j) for j,v in enumerate(items[i:i+per])) for i in range(0,len(items),per)]
    if shard and len(data)>512:
        fields=[]
        for begin in range(0,len(data),128):
            entry=f"{name}Field{begin//128}"
            chunk=items[begin*per:(begin+128)*per]
            body=[]
            pages(body,entry,chunk)
            shard(entry,body)
            fields.append((begin*per,f"{entry} (i-{begin*per})"))
        selector=balanced(fields,lambda a,b:(a[0],f"(if i<{b[0]} then {a[1]} else {b[1]})"))[1]
        lines.append(f"def {name} (i : Nat) : Nat := {selector}")
        return
    values=[]
    for j,v in enumerate(data):
        n=f"{name}p{j}"
        lines.append(f"private def {n} : Nat := {hex(v)}")
        values.append((j,n))
    def tree(a,b):
        return (a[0],f"(if j<{b[0]} then {a[1]} else {b[1]})")
    expr=balanced(values,tree)[1]
    lines.append(f"def {name} (i : Nat) : Nat := let j:=i/{per}; ({expr} >>> ((i%{per})*{width}))%{hex(1<<width)}")

def packlists(lines,name,seqs,shard=None):
    starts=[]
    data=[]
    for s in seqs:
        starts.append(len(data));data.extend(s)
    pages(lines,name+"Start",starts+[len(data)],shard)
    pages(lines,name+"Entry",data,shard)
    lines.append(f"def {name} (i : Nat) : List Nat := let a:={name}Start i; (List.range ({name}Start (i+1)-a)).map (fun j => {name}Entry (a+j))")

def source_refs(facts,packet,prefix):
    from p25_original import ADJACENT,read_original
    source=read_original(packet,ADJACENT)
    if not 0<prefix<=len(source):
        raise ValueError("invalid original source prefix")
    known={frozenset(raw):j for j,(raw,_,_) in enumerate(source)}
    result=[];complete=0
    for need,add,_ in facts:
        keys=[]
        while need:
            bit=need & -need
            keys.append(2*(bit.bit_length()-1))
            need-=bit
        if add:
            if add&(add-1):
                raise ValueError("non-Horn chart addition")
            keys.append(2*(add.bit_length()-1)+1)
        index=min((known.get(frozenset(part),len(source)) for k in range(1,len(keys)+1)
                   for part in combinations(keys,k)),default=len(source))
        result.append(min(prefix,index));complete+=index<len(source)
    print("direct rules",len(result),"matched by original prefix",sum(i<prefix for i in result),
          "matched by complete original dictionary",complete,flush=True)
    return result

def generate(out,path,doc,rows,expected,step,packet=None,source_prefix=0):
    stem="P14Direct"+"x".join(map(str,path))
    if source_prefix:
        stem+="Src"+str(source_prefix)
    ns="Census."+stem
    mods=[]
    def put(suffix,imps,lines):
        name=stem+suffix
        src="\n".join([*("import "+m for m in imps),"namespace "+ns,*PRE,OPEN,*lines,"end "+ns,""])
        f=out/(name+".lean")
        if not f.is_file() or f.read_text()!=src:
            f.write_text(src)
        mods.append(name)
        return name
    facts,nodes=doc["facts"],doc["nodes"]
    nf=len(facts)
    N=len(nodes)
    if not nf or nodes[-1][1]!=expected:
        raise ValueError("inconsistent direct subtree")
    r=[]
    ancestors=["DirectTreeUpper","trivial_search_p1_4","TrivialMaskTables","BitRupLanes"]
    ruleImports=ancestors.copy()
    def ruleShard(k,body):
        ruleImports.append(put(k,ancestors,body))
    pages(r,"need",[a for a,_,_ in facts],ruleShard)
    pages(r,"extra",[v.bit_length() for _,v,_ in facts],ruleShard)
    r+=["def db (i : Nat) : Rule := let a:=extra i; ⟨need i,if a=0 then 0 else 2^(a-1)⟩"]
    tag=[];x=[];y=[];z=[];seq=[]
    for _,_,w in facts:
        c=w[0]
        tag.append({"c":0,"h":1,"d":2}[c])
        if c=="c":
            x.append(w[1]);y.append(w[2]);z.append(w[3]);seq.append([])
        elif c=="h":
            x.append(w[1]);y.append(w[3]);z.append(0 if w[4] is None else 1+w[4]);seq.append(w[2])
        else:
            x.append(0);y.append(0);z.append(0);seq.append(w[1])
    for name,items in [("kind",tag),("arg0",x),("arg1",y),("arg2",z)]:
        pages(r,name,items,ruleShard)
    packlists(r,"args",seq,ruleShard)
    r+=["def ev (i : Nat) : Proof := match kind i with",
        "  | 0 => .clash (arg0 i) (arg1 i) (arg2 i)",
        "  | 1 => .walk ⟨arg0 i,args i,arg1 i⟩ (if arg2 i=0 then none else some (arg2 i-1))",
        "  | _ => .derive (args i)",
        "def rulesAt (i : Nat) := ruleOK p1_4 index db i (ev i)"]
    if packet:
        r.pop()
        ruleImports+=["DirectTreeSource","P14UpperOriginal"+("" if source_prefix==67557 else str(source_prefix))]
        pages(r,"ref",source_refs(facts,packet,source_prefix),ruleShard)
        r.append(f"def rulesAt (i : Nat) := DirectTreeSource.ok p1_4 index P14UpperChunks.original {source_prefix} ref db ev i")
    factsMod=put("Facts",ruleImports,r)
    nodeImports=[factsMod]
    def nodeShard(k,body):
        nodeImports.append(put(k,[factsMod],body))
    data=[]
    ns0=[[0,0,0,[]],*nodes]
    ed=[e for n in ns0 for e in n[3]]
    starts=[];pos=0
    for n in ns0:
        starts.append(pos);pos+=len(n[3])
    for name,items in [("req",[n[0] for n in ns0]),("total",[n[1] for n in ns0]),
                       ("row",[n[2] for n in ns0]),("edgeBase",[*starts,pos]),
                       ("child",[a for a,b in ed])]:
        pages(data,name,items,nodeShard)
    packlists(data,"tape",[b for a,b in ed],nodeShard)
    rms=[sum(1<<i for i in set(r)) for r in rows]
    lit=lambda xs:"["+",".join(map(str,xs))+"]"
    data+=["def tree (i : Nat) : Node := let b:=edgeBase i; ⟨req i,total i,row i,",
           "  (List.range (edgeBase (i+1)-b)).map (fun j => ⟨child (b+j),tape (b+j)⟩)⟩",
           f"def inputRows : List Nat := {lit(rms)}",
           f"def d : Data := ⟨inputRows,tree,db,{nf}⟩",
           "theorem rowEq : inputRows=p1_4.rows.map mask := by decide +kernel",
           "def nodeAt (i : Nat) := DirectTreeUpper.ok p1_4 d (i+1)"]
    treeMod=put("Nodes",nodeImports,data)
    joins=[];deps=[]
    for f,n,chunk in [("rulesAt",nf,8),("nodeAt",N,1)]:
        items=[]
        for i in range(0,n,chunk):
            k=min(chunk,n-i)
            items.append((i,k,f"{f}B{i}"))
        for i in range(0,len(items),step):
            lines=[f"theorem {h} : Lanes.segment {f} {lo} {k}=true := by decide +kernel"
                   for lo,k,h in items[i:i+step]]
            deps.append(put(f+"Checks"+str(i),[factsMod if f=="rulesAt" else treeMod],lines))
        def join(a,b):
            lo,k,left=a
            nxt,m,right=b
            assert lo+k==nxt
            h=f"{f}J{lo}_{k+m}"
            joins.append(f"private theorem {h} : Lanes.segment {f} {lo} {k+m}=true := Lanes.segment_join {f} {lo} {k} {m} {left} {right}")
            return lo,k+m,h
        _,_,last=balanced(items,join)
        joins.append(f"theorem {f}All : Lanes.segment {f} 0 {n}=true := {last}")
    joined=put("Joined",deps,joins)
    seed=sum(1<<i for i in set(path))
    mask=nodes[-1][0]
    lines=[f"theorem upper : count p1_4 {seed} ≤ {expected} := by",
           f"  have validRule : ∀ j<{nf}, Valid p1_4 (db j) := rules_sound cleanOptions indexed (fun j h => Lanes.segment_at rulesAt {nf} j rulesAtAll h)",
           f"  have nodesOK (j : Nat) (pos : 0<j) (le : j≤{N}) : DirectTreeUpper.ok p1_4 d j=true := by",
           f"    have got := Lanes.segment_at nodeAt {N} (j-1) nodeAtAll (by omega)",
           "    simpa only [nodeAt,Nat.sub_add_cancel pos] using got",
           f"  have b := @DirectTreeUpper.bound p1_4 d good_p1_4 rowEq validRule {N} nodesOK {N} (by decide) (by decide)",
           f"  rw [show (d.node {N}).m={mask} from by decide +kernel,show (d.node {N}).total={expected} from by decide +kernel] at b"]
    if packet:
        sem="P14UpperChunks.original_valid"+("" if source_prefix==67557 else "_"+str(source_prefix))
        lines[1]=(f"  have validRule : ∀ j<{nf}, Valid p1_4 (db j) := DirectTreeSource.rules cleanOptions indexed {sem} "
                  f"(fun j h => Lanes.segment_at rulesAt {nf} j rulesAtAll h)")
    if seed!=mask:
        rt=lit(doc["root"])
        lines += [f"  rw [execute_eq validRule {seed} {rt} (show execute db {nf} {seed} {rt}=some {mask} from by decide +kernel) (by decide +kernel)]"]
    lines+=["  exact b","#print axioms upper"]
    put("",[joined],lines)
    return mods

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--work",type=Path,required=True)
    p.add_argument("--path",nargs="*",type=int,default=[])
    p.add_argument("--condition",nargs="+",type=int,default=[])
    p.add_argument("--profile",nargs="+",type=int,help="measure single-option restrictions without generating Lean")
    p.add_argument("--children",action="store_true")
    p.add_argument("--frontier",action="store_true",help="print the exact byte ranges and syntactic masses under the first two original row choices")
    p.add_argument("--run",action="store_true")
    p.add_argument("--original-packet",type=Path,help="directory of the SHA-pinned original unblocked input packet")
    p.add_argument("--original-prefix",type=int,default=0,help="size of a previously kernel-checked source prefix")
    p.add_argument("--resume",action="store_true")
    p.add_argument("--reorder",action="store_true",help="choose row order afresh under a single chart and cross-check its contribution against the complete pinned tree")
    p.add_argument("--step",type=int,default=16)
    p.add_argument("--dependency",type=Path,action="append",default=[])
    a=p.parse_args()
    if bool(a.original_packet)!=bool(a.original_prefix):
        p.error("supply both --original-packet and --original-prefix")
    data,rows,root=scan()
    if a.frontier:
        print("first second start end nodes terminal_count")
        for i,x in root[4].items():
            for j,y in x[4].items():
                print(i,j,y[0],y[1],y[3],y[2])
        return
    if any(i<0 or i>=414 for i in a.path+a.condition):
        p.error("the original p1_4 chart indices are 0 through 413")
    n=visit(root,a.path)
    if a.profile or a.condition:
        geo=Geometry(TABLE);geo.precompute()
    if a.profile:
        for i in a.profile:
            raw,nodes,mass=restrict(rows,root,geo,[i])
            print(i,nodes,mass,len(raw),flush=True)
        return
    if a.children:
        print("split row",n[5],[(i,t[3],t[2]) for i,t in n[4].items()])
        return
    work=a.work.resolve();work.mkdir(exist_ok=True,parents=True)
    path=a.path+a.condition
    if not path:
        p.error("supply a path or a condition")
    raw,ct,mass=restrict(rows,n,geo,path) if a.condition else (data[n[0]:n[1]],n[3],n[2])
    if a.reorder:
        if a.path or len(a.condition)!=1:
            p.error("--reorder requires exactly one --condition and no --path")
        raw=rebuild_hints(work,a.condition[0])
    cert=proof(raw,sum(1<<i for i in set(path)))
    ct=len(cert["nodes"])
    mods=generate(work,path,cert,rows,mass,a.step,a.original_packet,a.original_prefix)
    del cert,root,n
    if a.run:
        core=["BitRupLanes","DirectGeometryRules","DirectGeometryCount","DirectTreeUpper"]
        if a.original_packet:
            core.append("DirectTreeSource")
        compile_modules(work,HERE,[*core,*mods],
                        [v.resolve() for v in a.dependency],970000,a.resume)
    print("address",a.path,"extra original options",a.condition,"nodes",ct,"upper",mass,"generated source bytes",
          sum((work/(m+".lean")).stat().st_size for m in mods),flush=True)

if __name__=="__main__":
    main()
