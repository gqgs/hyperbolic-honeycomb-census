"""Construct the symmetry-reduced p0_5 mixed fiber complement proposal."""
import argparse
from collections import deque, Counter
from hashlib import sha256
import json
import lzma
from pathlib import Path
from dead_options import source as geometry_rows
from p14_fiber_core import code, signed, slice_step
from itertools import chain
import subprocess
from p05_wide_symmetry import permutations
from three_cap_positive import table_data

HERE=Path(__file__).resolve().parent
SEED=(1,347,351,49,95,389)

def transports():
    perms={i:tuple(p) for i, _, p in permutations(0,5,range(6))}
    words={perms[0]:()}; todo=deque([perms[0]])
    while todo:
        p=todo.popleft()
        for i in (1,2):
            q=tuple(perms[i][v] for v in p)
            if q not in words:
                words[q]=(*words[p],i);todo.append(q)
    if len(words)!=6: raise ValueError("expected six transported chart maps")
    return [perms[i] for i in range(6)],[words[perms[i]] for i in range(6)]

def canon(rows,perms,clashes,fixed):
    arow,brow=rows[7],rows[1]
    for g,p in enumerate(perms[1:],1):
        inv=[p.index(i) for i in range(528)]
        # The representative maximizes (choice in row 7, choice in row 1).
        for a in arow:
            for b in arow:
                q=inv[b]
                if a>b or any(2*i in fixed for i in (a,q)):continue
                if a<b:
                    keys=(a,q)
                    if tuple(sorted(set(keys))) not in clashes:
                        yield keys,(g,a,q,-1,-1)
                else:
                    for c in brow:
                        for d in brow:
                            t=inv[d]
                            if c>=d or any(2*i in fixed for i in (c,t)):continue
                            keys=(a,q,c,t)
                            if not any(tuple(sorted((x,y))) in clashes for j,x in enumerate(keys) for y in keys[j+1:] if x!=y):
                                yield keys,(g,a,q,c,t)

def prepare(folder, model_file):
    masks=[m for m in map(int,model_file.read_text().splitlines()) if all(m>>i&1 for i in SEED)]
    if len(masks)!=len(set(masks)) or len(masks)!=13840:raise ValueError("incorrect mixed witnesses")
    rows=table_data("p0_5")[-2];ps,words=transports()
    def member(m,r):return next(i for i in r if m>>i&1)
    inv=[[p.index(i) for i in range(528)] for p in ps]
    def rank(m,p):return tuple(next(i for i in rows[k] if m>>p[i]&1) for k in (7,1))
    canonids=[j for j,m in enumerate(masks) if rank(m,inv[0])==max(rank(m,p) for p in inv)]
    if len(canonids)!=3026:raise ValueError("incorrect canonical witness count")
    truths=[((2*i+1,),"seed",i) for i in SEED]
    truths.extend((tuple(map(code,values)),kind,hint) for values,kind,hint in geometry_rows(folder,"p0_5")[0])
    fixed=set();origins=[]
    while True:
        before=len(fixed)
        for c,k,h in truths:
            if any(x in fixed for x in c):continue
            rest=[x for x in c if x^1 not in fixed]
            if not rest:raise ValueError("contradictory geometric seed")
            if len(rest)==1:
                fixed.add(rest[0]);origins.append((rest[0],c,k,h))
        if len(fixed)==before:break
    clashes={tuple(sorted(x//2 for x in c)) for c,k,h in truths if len(c)==2 and not any(x%2 for x in c)}
    truths.extend((tuple(2*x for x in sorted(set(keys))),"canon",hint) for keys,hint in canon(rows,ps,clashes,fixed))
    truths.extend((tuple(2*i for i in range(528) if masks[j]>>i&1),"block",j) for j in canonids)
    trimmed=[];seen=set()
    for c,k,h in truths:
        if any(x in fixed for x in c):continue
        rst=tuple(x for x in c if x^1 not in fixed)
        sc=frozenset(rst)
        if sc not in seen:
            trimmed.append((rst,k,h,c))
            seen.add(sc)
    print("seed",SEED,"fixed",len(fixed),"full witnesses",len(masks),"canonical",len(canonids),
        "source sizes",dict(Counter(k for _,k,_,_ in trimmed)),flush=True)
    return masks,words,origins,trimmed

def refutation(folder,solver,trimmed):
    formula=folder/"mixed.cnf";trace=folder/"mixed.lrat"
    with formula.open("w") as f:
        print("p cnf",528,len(trimmed),file=f)
        for c,_,_,_ in trimmed:print(*map(signed,c),0,file=f)
    rc=subprocess.run([str(solver),"-q","--no-binary","--lrat",str(formula),str(trace)],capture_output=True,timeout=180)
    if rc.returncode!=20: raise ValueError(f"expected UNSAT, solver status {rc.returncode}: {rc.stderr[:160]}")
    n=len(trimmed);row={j+1:c for j,(c,_,_,_) in enumerate(trimmed)};steps={}
    with trace.open() as f:
        for line in f:
            parts=line.split()
            if parts[1]=="d":continue
            v=list(map(int,parts));idx=v[0];sep=v.index(0,1);refs=v[sep+1:-1]
            if not refs or any(r<=0 or r>=idx for r in refs):raise ValueError("non-backward RUP")
            row[idx],steps[idx]=slice_step(row,tuple(map(code,v[1:sep])),refs)
            if not row[idx]:break
        else:raise ValueError("no empty clause")
    visited={idx};stack=[idx];sources=set()
    while stack:
        use,fin=steps[stack.pop()]
        for r in chain((a for a,u in use),[fin]):
            if r<=n:sources.add(r)
            elif r not in visited:visited.add(r);stack.append(r)
    print("retained",dict(Counter(trimmed[j-1][1] for j in sources)),"learned",len(visited),
          "refs",sum(1+len(steps[j][0]) for j in visited),flush=True)
    return sorted(sources),sorted(visited),row,steps

def build(src,model_file,scratch,dest,passes):
    masks,words,origins,trimmed=prepare(src,model_file)
    solver=HERE.parent/"lean-4.24.0-linux/bin/cadical"
    scratch.mkdir(parents=True,exist_ok=True)
    for i in range(passes):
        inputs,derived,clauses,proof=refutation(scratch,solver,trimmed)
        if i+1<passes:trimmed=[trimmed[j-1] for j in inputs]
    lookup={old:j for j,old in enumerate(inputs+derived)}
    facts=[];where={}
    def source(c,k,h):
        if k=="block":return [1,h]
        if k=="seed":return [2,h]
        key=(c,k,h)
        if key not in where:
            where[key]=len(facts);facts.append((k,h,c))
        return [0,where[key]]
    units=[(u,source(c,k,h)) for u,c,k,h in origins]
    initial=[]
    for j in inputs:
        residual,k,h,c=trimmed[j-1];initial.append((source(c,k,h),residual))
    doc=dict(seed=SEED,words=words,keys=[hex(m) for m in masks],units=units,facts=facts,inputs=initial)
    # Emit the larger learned section in sequence, avoiding a second copy of its graph.
    with lzma.open(dest,"wt",preset=4) as f:
        print(json.dumps(doc,separators=(",",":")),file=f)
        for j in derived:
            use,fin=proof[j]
            print(json.dumps((clauses[j],[(lookup[r],u) for r,u in use],lookup[fin]),separators=(",",":")),file=f)
    print("released",dest.stat().st_size,sha256(dest.read_bytes()).hexdigest(),flush=True)

if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("geometry",type=Path);cli.add_argument("masks",type=Path)
    cli.add_argument("scratch",type=Path);cli.add_argument("packet",type=Path)
    cli.add_argument("--passes",type=int,choices=(1,2,3),default=2)
    a=cli.parse_args();build(a.geometry,a.masks,a.scratch,a.packet,a.passes)
