"""Minimize, merge and backward-slice consecutive conditional RUP proofs.

The local backward graph records which negated conclusion literals actually
participated in the final conflict. A solver's stated clause can therefore be
replaced by a stronger independently replayable subclause. This makes geometry
learned in one frontier branch available in subsequent branches.
"""
import argparse,json,lzma
from itertools import chain
from pathlib import Path
from p05_c3_rup import write_pack
from dead_options import dimacs
from dead_options_rup import code

def opened(path):
    return lzma.open(path,'rt') if path.suffix=='.xz' else path.open()

def load_sources(folder,bank,indices):
    bankrows=bank.read_text().splitlines() if bank else []
    d={}
    for j in indices:
        if j<len(bankrows):
            b,k,*xs=map(int,bankrows[j].split());d[j]=(['bank',b,k],[-x-1 for x in xs])
    if len(d)==len(indices):return d
    rows=dimacs(folder/'p0_5.dead.cnf');j=len(bankrows)
    with (folder/'p0_5.compact.facts').open() as f:
        for line in f:
            tag,h=json.loads(line)
            if tag=="block":continue
            c=next(rows)
            if j in indices:d[j]=([tag,h],list(c))
            if len(d)==len(indices):break
            j+=1
    if indices!=d.keys():raise ValueError("missing geometric original")
    return d

def compile(paths,bank,folder,lookup=None):
    ids=set()
    for f in paths:
        with opened(f) as stream:
            for line in stream:
                if line.startswith('i '):ids.add(int(line[2:]))
    src=load_sources(folder,bank,ids) if lookup is None else {j:lookup(j) for j in ids}
    rows=[];index={};rootmap={};raw={}
    def claim(h,c,subsume=True):
        key=frozenset(c)
        if subsume and key in index:return index[key]
        j=len(rows);rows.append((h,c));index[key]=j
        return j
    for j in sorted(ids):
        h,c=src[j];raw[j]=claim(h,c)
    for f in paths:
        local={}
        def ref(j):return local[j] if j in local else raw[j]
        with opened(f) as lines:
            for line in lines:
                kind=line[0]
                if kind=='i':continue
                d=list(map(int,line[2:].split()));j=d[0]
                if kind=='b':
                    m=d[1];local[j]=claim(['forbidden',m],[-i-1 for i in range(m.bit_length()) if m>>i&1]);continue
                if kind=='g':
                    s=tuple(d[1:]);r=ref(j);target=[-1-k for k in s]
                    if not set(rows[r][1]).issubset(target):raise ValueError('weakened beyond original conclusion')
                    if not set(target)==set(rows[r][1]) or target!=rows[r][1]:
                        r=claim(['rup',[],r],target,False)
                    rootmap[s]=r;continue
                if kind!='l':raise ValueError('bad trace tag')
                z=d.index(0);c=d[1:z]
                same=index.get(frozenset(c))
                if same is not None:
                    local[j]=same;continue
                # Play against strengthened predecessors, tracking prior reasons.
                dead={k:None for k in c};why={};fin=None
                for old in chain(d[z+1:-1:2],[d[-1]]):
                    h=ref(old);cand=rows[h][1];free=[k for k in cand if k not in dead]
                    if not free:fin=h;break
                    if len(free)!=1:
                        if any(-k in dead for k in free):continue
                        raise ValueError(('nonunit',f,j,old,free))
                    k=free[0]
                    if -k not in dead:
                        dead[-k]=h;why[h]=(k,[(l,dead[l]) for l in cand if l!=k])
                if fin is None:raise ValueError('no contradiction')
                need=set();prem=set();todo=[(k,dead[k]) for k in rows[fin][1]]
                while todo:
                    l,h=todo.pop()
                    if h is None:prem.add(l)
                    elif h not in need:need.add(h);todo.extend(why[h][1])
                use=[[h,why[h][0]] for h in why if h in need]
                tight=[k for k in c if k in prem]
                local[j]=claim(['rup',use,fin],tight)
    live=set(rootmap.values());todo=list(live)
    while todo:
        j=todo.pop();h,c=rows[j]
        if h[0]!='rup':continue
        for i in chain((a for a,_ in h[1]),[h[2]]):
            if i not in live:live.add(i);todo.append(i)
    order=sorted(i for i in live if rows[i][0][0]!='rup')+sorted(i for i in live if rows[i][0][0]=='rup')
    trans={k:j for j,k in enumerate(order)}; compact=[]
    for j in order:
        h,c=rows[j]
        if h[0]=='rup':h=['rup',[[trans[k],code(x)] for k,x in h[1]],trans[h[2]]]
        compact.append([h,list(map(code,c))])
    return dict(rows=compact,goals=[[trans[j],list(s)] for s,j in rootmap.items()])

def main():
    from collections import Counter
    p=argparse.ArgumentParser();p.add_argument('out',type=Path);p.add_argument('traces',nargs='+',type=Path)
    p.add_argument('--bank',type=Path);p.add_argument('--input',type=Path,default=Path('.trivial-search'))
    a=p.parse_args();doc=compile(a.traces,a.bank,a.input);write_pack(a.out,doc)
    tags=Counter(row[0][0] for row in doc['rows'])
    print('roots',len(doc['goals']),'counts',tags,'hints',sum(len(h[1])+1 for h,c in doc['rows'] if h[0]=='rup'),'bytes',a.out.stat().st_size)
if __name__=='__main__':main()
