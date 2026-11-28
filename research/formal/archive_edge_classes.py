"""Generate an exact one-edge language invariant for original p1_4 records.

The kernel verifies all positive-rank probes, the local labels, the allowable
roots, and each selected archived record's minimum signature.
"""
from pathlib import Path
from collections import deque
import argparse
import numpy as np
from archive_colors import archive_cases, lane

HERE=Path(__file__).resolve().parent


def prepare():
    name,n,vs,tags,machines=next(t for t in archive_cases() if t[0]=="p1_4")
    moves=np.array([[lane(v,q) for q in range(n)] for v in vs])
    tags=np.array([lane(tags,q)%7 for q in range(n)])
    allq=np.arange(n)
    color=tags.copy()
    while True:
        _,new=np.unique(np.column_stack([color,*(color[v] for v in moves)]),axis=0,return_inverse=True)
        if np.array_equal(new,color):
            break
        color=new
    reps=[int(np.flatnonzero(color==i)[0]) for i in range(int(color.max())+1)]
    roots=np.flatnonzero(color==color[0])
    probes=[]
    output=[0]*n
    while True:
        pair=next(((x,y) for x in reps for y in reps if x<y and output[x]==output[y]),None)
        if pair is None:
            break
        todo=deque([(pair,())])
        seen={pair}
        while todo:
            (x,y),w=todo.popleft()
            if tags[x]!=tags[y]:
                break
            for k,perm in enumerate(moves):
                z=(perm[x],perm[y])
                if z not in seen:
                    seen.add(z)
                    todo.append((z,(*w,k+1)))
        else:
            raise ValueError("no distinguishing local word")
        q=allq
        for k in w:
            q=moves[k-1,q]
        output=[8*x+int(tags[j]) for x,j in zip(output,q)]
        probes.append(w)
    assert len(set(output))==len(reps)
    paths={0:()}
    queue=deque([0])
    while queue:
        x=queue.popleft()
        for r,v in enumerate(moves,1):
            j=v[x]
            if j not in paths:
                paths[j]=(*paths[x],r)
                queue.append(j)
    paths=[paths[x] for x in range(n)]
    at=[]
    for w in paths:
        q=roots
        for r in w:
            q=moves[r-1,q]
        at.append(q.tolist())
    at=np.array(at).T
    perms=np.array([[lane(e,q) for q in range(n)] for _,e in machines],dtype=np.int16)
    data=color[perms[:,at]]
    # Selecting one column per distinct contact pattern avoids redundant probes.
    selected=[]
    seen=set()
    for x in range(n):
        col=tuple(data[:,:,x].ravel())
        if len(set(col))>1 and col not in seen:
            selected.append(x)
            seen.add(col)
    def classes(cols):
        # Lexicographic minimum of four anchors; exact, collision-free packing.
        vals={}
        for j,sub in enumerate(data[:,:,cols]):
            key=min(tuple(map(int,r)) for r in sub)
            vals.setdefault(key,j)
        return vals
    # Greedy order keeps the checked signature short. Prefix color IDs are
    # assigned in lexicographic order, so minimizing the extension is exact.
    wanted=len(classes(selected))
    prefix=np.zeros((len(machines),len(roots)),dtype=np.int64)
    candidates=selected[:]
    selected=[]
    while candidates:
        def reduction(x):
            ext=prefix*len(reps)+data[:,:,x]
            return len(np.unique(ext.min(axis=1)))
        x=max(candidates,key=reduction)
        selected.append(x)
        candidates.remove(x)
        ext=prefix*len(reps)+data[:,:,x]
        _,recoded=np.unique(ext,return_inverse=True)
        prefix=recoded.reshape(ext.shape)
        if reduction(x)==wanted and len(np.unique(prefix.min(axis=1)))==wanted:
            break
    records=classes(selected)
    print("local orbits",len(reps),"local probes",len(probes),"crossed probes",len(selected),
          "classes",len(records),"roots",roots.tolist(),flush=True)
    return (n,probes,[output[q] for q in reps],color.tolist(),roots.tolist(),
            [paths[x] for x in selected],at[:,selected].tolist(),machines,records)



def put(path,text):
    if not path.is_file() or path.read_text()!=text:
        path.write_text(text)


def lean_list(xs):
    if isinstance(xs,(list,tuple,range)):
        return "["+",".join(lean_list(x) for x in xs)+"]"
    return str(int(xs))


def generate(out, chunk=2, limit=None):
    n,probes,keys,labs,roots,paths,starts,machines,records=prepare()
    prelude="set_option maxHeartbeats 0\nset_option maxRecDepth 100000\nset_option Elab.async false\nnamespace Census.ArchiveEdge.P14\n"
    end="end Census.ArchiveEdge.P14\n"
    def local(ws):
        return [[x-1 for x in w] for w in ws]
    def packed(xs):
        h=0
        for x in xs:
            h=128*h+x
        return h
    blocks=(len(machines)+39)//40
    base="ArchiveEdgeP14Base"
    put(out/(base+".lean"),"import ArchiveEdgeCheck\nimport RuntimeData\n"+prelude+
        "def F : Frame := ⟨"+",".join([lean_list(local(probes)),lean_list(keys),
            hex(sum(int(c)<<(9*q) for q,c in enumerate(labs))),lean_list(roots),
            lean_list(local(paths)),lean_list(starts)])+"⟩\n"+
        "def pool := ["+",".join(f"m1_4b{i}" for i in range(blocks))+"]\n"+
        "theorem original : pool.flatten = m1_4 := by simp only [pool,m1_4,List.flatten_cons,List.flatten_nil,List.append_nil,List.append_assoc]\n"+
        "def labelAt (x : Nat) := slot F.labels x == F.keys.idxOf (observe p1_4 F.tests x)\n"+
        end)
    ordered=sorted((packed(key),j,machines[j][0]) for key,j in records.items())
    if limit is not None:
        if limit<1 or limit>len(ordered) or limit%chunk:
            raise ValueError("prefix must have positive even size within the record count")
        ordered=ordered[:limit]
    mods=[base]
    starts=list(range(0,n,12))
    for first in starts:
        mod="ArchiveEdgeP14Labels"+str(first)
        put(out/(mod+".lean"),f"import {base}\n"+prelude+
            f"def xs{first} : List Nat := "+lean_list(range(first,min(first+12,n)))+"\n"+
            f"theorem lab{first} : xs{first}.all labelAt = true := by decide +kernel\n"+end)
        mods.append(mod)
    profile="ArchiveEdgeP14Frame"
    put(out/(profile+".lean"),"".join(f"import {m}\n" for m in mods[1:])+prelude+
        "theorem frame : F.valid p1_4 := by\n"+
        "  have eq : List.range p1_4.n = "+" ++ ".join(f"xs{i}" for i in starts)+" := by decide +kernel\n"+
        "  have c : (List.range p1_4.n).all labelAt=true := by\n"+
        "    rw [eq]; simp only [List.all_append,"+",".join(f"lab{i}" for i in starts)+",Bool.and_self]\n"+
        "  exact ⟨fun x hx => beq_iff_eq.mp (List.all_eq_true.mp c x (List.mem_range.mpr hx)),by decide +kernel,by decide +kernel⟩\n"+end)
    mods.append(profile)
    for first in range(0,len(ordered),chunk):
        ident=f"b{first}"
        mod=f"ArchiveEdgeP14Rows{first}"
        entries="["+",".join(f"⟨{j},{hex(m)},{hex(machines[j][1])},{hex(k)}⟩" for k,j,m in ordered[first:first+chunk])+"]"
        put(out/(mod+".lean"),f"import {base}\n"+prelude+
            f"def {ident} : List Entry := {entries}\n"+
            f"theorem ok{first} : {ident}.all (accepts p1_4 F pool) = true := by decide +kernel\n"+end)
        mods.append(mod)
    suffix="" if limit is None else "Prefix"+str(limit)
    summary="ArchiveEdgeP14Data"+suffix
    scope=prelude if not suffix else prelude.replace("namespace Census.ArchiveEdge.P14","namespace Census.ArchiveEdge.P14."+suffix)
    close=end if not suffix else end.replace("Census.ArchiveEdge.P14","Census.ArchiveEdge.P14."+suffix)
    bundles=[]
    for i in range(0,len(ordered),32):
        last=min(i+32,len(ordered))
        idx=range(i,last,chunk)
        group=f"ArchiveEdgeP14Bundle{i}To{last}"
        body=f"def es{i}To{last} := "+" ++ ".join(f"b{j}" for j in idx)+"\n"
        body+=f"theorem span{i}To{last} : Span p1_4 F pool es{i}To{last} {hex(ordered[i][0])} {hex(ordered[last-1][0])} {last-i} := by\n"
        body+="  apply span_block\n"
        body+=f"  · simp only [es{i}To{last},List.all_append,"+",".join(f"ok{j}" for j in idx)+",Bool.and_self]\n"
        body+="  · decide +kernel\n  · decide +kernel\n  · decide +kernel\n"
        put(out/(group+".lean"),"import ArchiveEdgeOrder\n"+"".join(f"import ArchiveEdgeP14Rows{j}\n" for j in idx)+prelude+body+end)
        bundles.append((group,f"es{i}To{last}",f"span{i}To{last}"))
        mods.append(group)
    def balanced(xs,fn):
        if len(xs)==1:
            return xs[0]
        m=len(xs)//2
        return fn(balanced(xs[:m],fn),balanced(xs[m:],fn))
    body="def entries : List Entry := "+balanced([s for _,s,_ in bundles],lambda a,b:f"({a} ++ {b})")+"\n"
    body+=(f"theorem allSpan : Span p1_4 F pool entries {hex(ordered[0][0])} {hex(ordered[-1][0])} {len(ordered)} := "+
        balanced([s for _,_,s in bundles],lambda a,b:f"(Span.join {a} {b} (by decide +kernel) (by decide +kernel) (by decide +kernel))")+"\n")
    body+="theorem accepted : entries.all (accepts p1_4 F pool)=true := allSpan.checked\n"
    body+=f"theorem size : entries.length={len(ordered)} := allSpan.size\n"
    body+="theorem strict : (entries.map Entry.key).Pairwise (· < ·) := allSpan.ordered\n#print axioms strict\n"
    put(out/(summary+".lean"),f"import {profile}\n"+"".join(f"import {m}\n" for m,_,_ in bundles)+scope+body+close)
    geom="ArchiveEdgeP14"+suffix+"Geometry"
    if suffix:
        template=(HERE/"ArchiveEdgeP14Geometry.lean").read_text().replace("import ArchiveEdgeP14Data","import "+summary)
        template=template.replace("Census.ArchiveEdge.P14","Census.ArchiveEdge.P14."+suffix).replace("1070",str(limit))
        put(out/(geom+".lean"),template)
    return [*mods,summary,"ArchiveEdgeGeometry",geom]


def main():
    import os
    from archive_positive import compile_modules
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output",type=Path,required=True)
    parser.add_argument("--archive-dir",type=Path,required=True)
    parser.add_argument("--positive-kernel",type=Path,required=True)
    parser.add_argument("--positive-dir",action="append",type=Path,default=[],help="additional checked numeric shard directory for a split build")
    parser.add_argument("--physical-dir",type=Path,required=True)
    parser.add_argument("--run",action="store_true")
    parser.add_argument("--resume",action="store_true")
    parser.add_argument("--only")
    parser.add_argument("--first",type=int,help="check an even-sized prefix of sorted keys")
    a=parser.parse_args()
    out=a.output.resolve()
    out.mkdir(exist_ok=True,parents=True)
    mods=["ArchiveEdgeCheck","ArchiveEdgeOrder",*generate(out,limit=a.first)]
    if a.only:
        import re
        mods=[m for m in mods if re.search(a.only,m)]
    if a.run:
        dirs=[a.archive_dir.resolve(),a.positive_kernel.resolve(),*(p.resolve() for p in a.positive_dir),a.physical_dir.resolve(),
              *(Path(x) for x in os.environ.get("LEAN_PATH","").split(os.pathsep) if x)]
        compile_modules(out,HERE,mods,dirs,1600000,a.resume)


if __name__=="__main__":
    main()
