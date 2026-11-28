"""Minimize a geometric proof DAG by deleting unused chart premises and earlier subsumed records.
The output uses precisely the input arithmetic proof language. Its independent replay is mandatory.
"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from pathlib import Path
from p05_chart2_pack import read, write, replay, WIDTH
from p05_upper_sample import geometry

SLOT=(1<<WIDTH)-1

def bits(m):
    while m:
        low=m & -m
        yield low.bit_length()-1
        m-=low

def unpack(n,w,k):
    return [(n>>(w*j))%2**w for j in range(k)]

def deps(rule):
    op=rule%8;b=rule//8
    if op==3:return [(b>>10)&SLOT]
    if op==4:return [b]
    if op==5:return unpack(b>>11,WIDTH,(b>>5)%64)
    return []

def reindex(rule,move):
    op=rule%8;b=rule//8
    if op==3:b=(b&~(SLOT<<10)) | (move((b>>10)&SLOT)<<10)
    if op==4:b=move(b)
    if op==5:b=b%2048+sum(move(k)<<(11+WIDTH*j) for j,k in enumerate(deps(rule)))
    return 8*b+op

def order_by_height(keys,rules):
    """Primitive geometric facts of every subtree are available to every later deduction."""
    heights=[]
    for r in rules:heights.append(1+max((heights[k] for k in deps(r)),default=-1))
    goal=len(keys)-1
    order=sorted(range(goal),key=lambda j:(heights[j],keys[j][0].bit_count(),j))+[goal]
    ren={k:j for j,k in enumerate(order)}
    return [keys[k] for k in order],[reindex(rules[k],ren.__getitem__) for k in order]

def signed_options(rules):
    bank=defaultdict(dict)
    for r in rules:
        if r%8!=3:continue
        b=r//8;w=b>>(10+WIDTH);s=0
        for i in unpack(w>>21,10,(w>>18)%8):s|=1<<i
        bank[b%1024].setdefault(s,w)
    return {k:sorted(z.items(),key=lambda entry:(entry[0].bit_count(),entry[0]))
           for k,z in bank.items()}

def minimize(keys,rules,alternate=None):
    rows=geometry()[2]
    new=[];steps=[];indices=[];seen={};byAtom=defaultdict(list)
    def add(m,n,rule):
        key=m,n
        if key not in seen:
            i=len(new);seen[key]=i;new.append(key);steps.append(rule)
            if n==0 and m:
                atom=min(bits(m),key=lambda k:len(byAtom[k]))
                byAtom[atom].append((m,i))
        return seen[key]
    def zero(m):
        hit=seen.get((m,0))
        if hit is not None:return hit
        for a in bits(m):
            for v,i in byAtom[a]:
                if v & ~m == 0:return i
        return None
    for index,((m,n),r) in enumerate(zip(keys,rules,strict=True)):
        old=m
        hit=zero(m)
        if hit is not None:indices.append(hit);continue
        b=r//8;op=r%8
        if op==0:m=1<<b
        elif op==1:m=(1<<(b%1024)) | (1<<((b>>10)%1024))
        elif op in (2,3):
            w=b if op==2 else b>>(10+WIDTH)
            s=0
            for x in unpack(w>>21,10,(w>>18)%8):s|=1<<x
            if op==2:m=s
            else:
                k=indices[(b>>10)&SLOT];target=1<<(b%1024);prem,t=new[k]
                if prem & ~old==0:indices.append(k);continue
                base=prem &~target
                if alternate:
                    best=((base|s).bit_count(),s,w)
                    for path,alt in alternate[b%1024]:
                        if path & ~old:continue
                        candidate=((base|path).bit_count(),path,alt)
                        if candidate<best:best=candidate
                    _,s,w=best
                    r=8*((b%2**(10+WIDTH))+(w<<(10+WIDTH)))+3
                m=s | base;n=t
        elif op==4:indices.append(indices[b]);continue
        elif op==5:
            row=rows[b%32];kids=[indices[j] for j in deps(r)]
            easy=[k for k in kids if new[k][0]&~m==0 and new[k][1]<=n]
            if easy:indices.append(min(easy,key=lambda k:new[k][1]));continue
            m=0;n=0
            for i,k in zip(row,kids,strict=True):
                a,t=new[k];m|=a & ~(1<<i);n+=t
        elif op!=6:raise ValueError(("bad opcode",op))
        if m&~old or n>keys[index][1]:raise ValueError(("not a strengthening",index))
        r=reindex(r,indices.__getitem__)
        hit=zero(m)
        indices.append(hit if hit is not None else add(m,n,r))
    goal=indices[-1]
    if new[goal]!=keys[-1]:
        j=len(new);new.append(keys[-1]);steps.append(8*goal+4);goal=j
    live={goal}
    for k in range(goal,-1,-1):
        if k in live:live.update(deps(steps[k]))
    order=sorted(live);ren={k:j for j,k in enumerate(order)}
    return [new[j] for j in order],[reindex(steps[j],ren.__getitem__) for j in order]

def main():
    a=ArgumentParser(description=__doc__);a.add_argument("input",type=Path);a.add_argument("output",type=Path)
    a.add_argument("--reorder",action="store_true",help="consider all already-proved simpler deductions first")
    a.add_argument("--alternate",action="store_true",help="use other original polygon routes for the same chart")
    arg=a.parse_args();keys,rules=read(arg.input)
    old=len(keys);goal=replay(keys,rules)
    alt=signed_options(rules) if arg.alternate else None
    while True:
        if arg.reorder:keys,rules=order_by_height(keys,rules)
        k,r=minimize(keys,rules,alt)
        if replay(k,r)!=goal:raise ValueError("conclusion changed")
        print("checked records",len(keys),"->",len(k),dict(Counter(v%8 for v in r)),flush=True)
        if len(k)>=len(keys):break
        keys,rules=k,r
    write(arg.output,keys,rules)
    print("retained",len(keys),"of",old,"goal",goal,"bytes",arg.output.stat().st_size)
if __name__=="__main__":main()
