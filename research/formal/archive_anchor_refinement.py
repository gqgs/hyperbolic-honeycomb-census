"""Reduce global flag observation to machines on one local orbit of root flags.

Positive ranks act within a vertex star. Equal positive-word languages fix a
local type. A probe follows a positive word, crosses rank zero, observes that
local type and follows a type-dependent positive word back to the chosen
root type. All paths and refinements are shared within each link family.
"""
from collections import deque
from hashlib import sha256
import argparse
import numpy as np
from archive_colors import archive_cases, lane


PROBES = {
    "p0":[220,217,102,290,132,305,193,122,93,58,53,331],
    "p1":[217,102,290,163,305,193,89,93,204,331,32],
    "p2":[61,246,102,295,9,206,305,89,93,204,53,331],
    "p4":[0],"p5":[8],
}


def refine(keys):
    order=np.lexsort(tuple(keys[::-1]))
    changed=np.zeros(len(order),dtype=bool)
    for key in keys:
        a=key[order]
        changed[1:] |= a[1:]!=a[:-1]
    result=np.empty(len(order),dtype=np.int32)
    result[order]=np.cumsum(changed,dtype=np.int32)
    return result


def paths(step, source):
    result={source:()}
    todo=deque([source])
    while todo:
        x=todo.popleft()
        for i,v in enumerate(step):
            y=int(v[x])
            if y not in result:
                result[y]=(*result[x],i)
                todo.append(y)
    return result


def local_tables(tables):
    n=sum(t[1] for t in tables)
    c=np.zeros(n,dtype=np.int32)
    step=np.zeros((3,n),dtype=np.int32)
    start=0
    for _,s,rows,tags,_ in tables:
        for q in range(s):
            c[start+q]=lane(tags,q)%7
            for i,v in enumerate(rows):
                step[i,start+q]=start+lane(v,q)
        start+=s
    while True:
        new=refine([c,*(c[v] for v in step)])
        if np.array_equal(new,c):
            break
        c=new
    start=0
    locals={}
    for name,n,_,_,_ in tables:
        locals[name]=c[start:start+n],step[:,start:start+n]-start
        start+=n
    return locals


def machine(group, local):
    ref=max(group,key=lambda t:t[1])[0]
    lab,step=local[ref]
    root=int(lab.min())
    types=set(lab.tolist())
    reps={z:int(np.flatnonzero(lab==z)[0]) for z in types}
    refroot=reps[root]
    frames=paths(step,refroot)
    if len(frames)!=len(lab):
        raise ValueError("disconnected reference star")
    way={z:min((w for q,w in paths(step,r).items() if lab[q]==root),key=lambda w:(len(w),w))
         for z,r in reps.items()}
    probe=[frames[q] for q in range(len(lab))]
    labels=[]
    nexts=[]
    starts=[]
    total=0
    for name,n,_,_,records in group:
        lab,step=local[name]
        if types!=set(lab.tolist()):
            raise ValueError("local languages differ across subgroup tables")
        roots=np.flatnonzero(lab==root)
        mates={}
        for j,q in enumerate(roots):
            mates[int(q)]=j
        at=[]
        for w in probe:
            q=roots
            for r in w:
                q=step[r,q]
            at.append(q)
        at=np.array(at).T
        back=[]
        for q in range(n):
            u=q
            for r in way[int(lab[q])]:
                u=step[r,u]
            back.append(mates[int(u)])
        back=np.array(back,dtype=np.int32)
        for _,e in records:
            end=np.array([lane(e,q) for q in range(n)],dtype=np.int16)[at]
            labels.append(lab[end])
            nexts.append(back[end]+total)
            starts.append(total)
            total+=len(roots)
    return (np.concatenate(labels),np.concatenate(nexts),starts,len(types),len(probe))


def separations(labels, targets, starts, probes, limit):
    obs=[labels[:,j] for j in probes]
    links=[targets[:,j] for j in probes]
    c=refine(obs)
    distinct=[]
    while len(distinct)<limit:
        minima=np.minimum.reduceat(c,starts)
        distinct.append(len(np.unique(minima)))
        if distinct[-1]==len(starts):
            break
        d=refine([c,*(c[x] for x in links)])
        if np.array_equal(d,c):
            break
        c=d
    return distinct,minima


def modular(labels,targets,starts,probes):
    # Arithmetic in Z/(2^64), identical mixer within each link family.
    # Distinct results certify distinction even if a mixer happens to collide.
    row=np.zeros(labels.shape[0],dtype=np.uint64)
    for j in probes:
        row=row*np.uint64(65599)+labels[:,j].astype(np.uint64)
    counts=[]
    for base in [1000003,16777619,1099511628211,11400714819323198485]:
        counts.append(len(np.unique(np.minimum.reduceat(row,starts))))
        nxt=row.copy()
        for j in probes:
            nxt=nxt*np.uint64(base)+row[targets[:,j]]
        row=nxt
    mins=np.minimum.reduceat(row,starts)
    return [*counts,len(np.unique(mins))],mins


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--probes",type=int,help="check a deterministic finite sample instead of every local flag")
    parser.add_argument("--all-probes",action="store_true",help="run the full 336-probe comparison")
    parser.add_argument("--reduce",action="store_true",help="greedily delete probes while retaining all distinct minima at depth three")
    args=parser.parse_args()
    tables=list(archive_cases())
    local=local_tables(tables)
    groups={}
    for t in tables:
        groups.setdefault(t[0].split("_")[0],[]).append(t)
    seen=set()
    data=[]
    residues=[]
    for case,group in groups.items():
        colors=set(local[group[0][0]][0].tolist())
        if seen & colors:
            raise ValueError("positive-rank languages shared by two link types")
        seen.update(colors)
        labels,targets,starts,nt,n=machine(group,local)
        probes=range(n) if args.all_probes else PROBES[case]
        if args.probes is not None:
            probes=np.random.default_rng(17041).permutation(n)[:args.probes]
        if args.reduce:
            probes=list(map(int,probes))
            if separations(labels,targets,starts,probes,3)[0][-1]!=len(starts):
                raise ValueError("initial probes do not separate at depth three")
            for x in probes[:]:
                reduced=[j for j in probes if j!=x]
                if reduced and separations(labels,targets,starts,reduced,3)[0][-1]==len(starts):
                    probes=reduced
            print("sufficient probe indices",case,probes,flush=True)
        counts,mins=separations(labels,targets,starts,probes,16)
        print(case,"local types",nt,"root flags",labels.shape[0],"probes",len(probes),
              "record minima at each depth",counts,"of",len(starts),flush=True)
        data.append(mins.astype("<i4").tobytes())
        nums,vals=modular(labels,targets,starts,probes)
        print(case,"modular minima at depths 1–5",nums,flush=True)
        residues.append(vals.astype("<u8").tobytes())
    print("case-ordered final minima SHA-256",sha256(b"".join(data)).hexdigest())
    print("case-ordered final modular minima SHA-256",sha256(b"".join(residues)).hexdigest())


if __name__=="__main__":
    main()
