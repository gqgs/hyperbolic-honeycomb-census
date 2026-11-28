"""Produce conditional CaDiCaL (untrusted) RUP certificates. CaDiCaL never supplies a
geometric premise. Lift the restricted derivation by adjoining the negations of all
branch assumptions to each learned clause. Boolean simplification is independently
checked by walking each actual LRAT antecedent against the lifted clause."""
import argparse
import json
import subprocess
import tempfile
from itertools import chain
from pathlib import Path
from bit_rup_slice import backward,header

def literals(m):
    while m:
        b=m&-m
        yield b.bit_length()
        m-=b

def arena(folder,bank):
    data=(folder/'p0_5.dead.cnf').read_bytes().splitlines()
    n,raw_count=header(folder/'p0_5.dead.cnf')
    assert int(data[0].split()[3])==raw_count
    pure=data[1:-1]
    assert len(pure)==raw_count-1
    extra=[]
    if bank:
        for line in bank.read_bytes().splitlines():
            a=list(map(int,line.split()))[2:]
            extra.append((' '.join(str(-1-k) for k in a)+' 0').encode())
    return n,extra+pure

def run(n,rows,seed,solver,blockers,work):
    # The geometric row identifiers match the input-replay generator. Added
    # blocker rows follow them. Temporary seed units are lifted out below.
    base=len(rows)+len(blockers);cols=base+len(seed)
    inp=work/'formula.cnf';proof=work/'solve.lrat'
    with inp.open('wb') as f:
        f.write(f'p cnf {n} {cols}\n'.encode())
        for ls in rows:f.write(ls+b'\n')
        for a in blockers:f.write((' '.join(str(-v) for v in literals(a))+' 0\n').encode())
        for k in seed:f.write(f'{k+1} 0\n'.encode())
    proc=subprocess.run([str(solver),'--lrat','--no-binary','-q',str(inp),str(proof)],stdout=subprocess.DEVNULL)
    if proc.returncode!=20:raise ValueError(('not unsatisfiable',seed,proc.returncode))
    with proof.open('rb') as f:
        f.seek(max(0,proof.stat().st_size-32768))
        final=int(f.read().splitlines()[-1].split(maxsplit=1)[0])
    used,learned,statistics=backward(proof,final,cols)
    db={}
    for i in used:
        if i<=len(rows):db[i]=list(map(int,rows[i-1].split()[:-1]))
        elif i<=base:db[i]=[-v for v in literals(blockers[i-1-len(rows)])]
        else:db[i]=[1+seed[i-1-base]]
    # Raw trace uses zero-based IDs and excludes temporary assumptions.
    outputs={}
    neg=[-1-k for k in seed]
    for j in sorted(learned):
        cl,ants=learned[j];dst=list(dict.fromkeys(neg+cl))
        dead=set(dst);steps=[]
        if any(-x in dead for x in dead):
            # This line is a tautology under the branch conditions. Such
            # antecedents are never necessary to propagate from these conditions.
            db[j]=dst;continue
        for h in ants:
            if base<h<=cols:continue
            rest=[k for k in db[h] if k not in dead]
            if not rest:
                outputs[j]=(dst,steps,h);break
            if len(rest)==1:
                k=rest[0]
                if -k not in dead:
                    if h>cols and h not in outputs:raise ValueError('tautology used as a forcing clause')
                    steps.append((h,k));dead.add(-k)
                continue
            if any(-k in dead for k in rest):continue
            raise ValueError(('antecedent does not propagate',j,h,rest))
        else:raise ValueError(('lift did not reach a conflict',j))
        db[j]=dst
    todo=[final];live=set()
    while todo:
        i=todo.pop()
        if i in live:continue
        live.add(i)
        if i>cols:
            c,steps,last=outputs[i]
            todo.extend(j for j,_ in steps);todo.append(last)
    return statistics,[(j,db[j]) for j in sorted(live) if j<=base],[(i,outputs[i]) for i in sorted(live) if i>cols],final

def main():
    p=argparse.ArgumentParser();p.add_argument('goals',type=Path);p.add_argument('out',type=Path)
    p.add_argument('--bank',type=Path);p.add_argument('--folder',type=Path,default=Path('.trivial-search'))
    p.add_argument('--solver',type=Path,default=Path('../lean-4.24.0-linux/bin/cadical'));p.add_argument('--masks',type=Path)
    a=p.parse_args();a.out.mkdir(exist_ok=True,parents=True)
    n,db=arena(a.folder,a.bank);masks=list(map(int,a.masks.read_bytes().splitlines())) if a.masks else []
    with tempfile.TemporaryDirectory() as temp:
        for line in a.goals.read_text().splitlines():
            seed=list(map(int,line.split()));s=sum(1<<i for i in seed)
            bl=[m for m in masks if m&s==s]
            basename='x'.join(map(str,seed))
            out=a.out/(basename+'.trace')
            if out.exists():continue
            stats,initial,learn,final=run(n,db,seed,a.solver,bl,Path(temp))
            with out.open('w') as f:
                for j,c in initial:
                    if j>len(db):print('b',j-1,bl[j-len(db)-1],file=f)
                    else:print('i',j-1,file=f)
                for j,(c,steps,last) in learn:
                    print('l',j-1,*c,0,*(v for i,k in steps for v in (i-1,k)),last-1,file=f)
                print('g',final-1,*seed,file=f)
            print(basename,'expected',len(bl),'source',len(initial),'learned',len(learn),'hints',sum(len(r[1])+1 for j,r in learn),'raw',stats,'trace',out.stat().st_size,flush=True)
if __name__=='__main__':main()
