"""Check the portable chart-3 upper bound without CaDiCaL, cofactoring,
generated RUP witnesses, mask archives or a trusted expected answer. The source
geometry is reconstructed from the original Lean table. Source-bank references
are bounds in two earlier unblocked geometric DAGs and can be rechecked here.
"""
from pathlib import Path
import argparse,hashlib,lzma
from collections import Counter
from p05_chart2_pack import read as read_dag,replay as replay_dag
from p05_chart2_minimize import bits
from p05_upper_sample import geometry
from p05_c3_wire import integer,MAGIC

def negative(m):return sum(1<<(2*k) for k in bits(m))

def replay(path,bankfiles,recheck):
    n,period,rows,arcs,lookup=geometry()
    row_masks=[sum(1<<x for x in r) for r in rows]
    banks=[]
    for f in bankfiles:
        keys,steps=read_dag(f)
        if recheck:replay_dag(keys,steps)
        banks.append(keys)
    dom=[sum(1<<x for x in a) for a in arcs]
    words=[];freq=Counter();bans=set();hints=0
    with lzma.open(path,'rb') as f:
        if f.read(len(MAGIC))!=MAGIC:raise ValueError('invalid archive format')
        total,root=integer(f),integer(f)
        if root>=total:raise ValueError('root outside archive')
        for j in range(total):
            w=integer(f);tag=f.read(1)
            if len(tag)!=1 or w.bit_length()>1056:raise ValueError(('malformed row',j))
            t=tag[0];freq[t]+=1
            if t==6:
                dead=w;steps=integer(f);hints+=steps+1;ok=True
                for _ in range(steps):
                    k,v=divmod(integer(f),2048)
                    if k>=j or v>=1056 or words[k]&~(dead|1<<v):raise ValueError(('nonunit',j,k,v))
                    dead|=1<<(v^1)
                end=integer(f);ok=end<j and not words[end]&~dead
            else:
                x=integer(f)
                if t==0:ok=x<len(rows) and all(w>>(2*k+1)&1 for k in rows[x])
                elif t in (1,2):
                    ns=[a//2 for a in bits(w) if a%2==0]
                    if t==1:ok=len(ns)==2 and ns[0]!=ns[1] and dom[ns[0]]&dom[ns[1]]!=0
                    else:
                        z=x;ok=x<n
                        # DIMACS geometry lists negative chart literals first,
                        # with larger chart indices first. Preserve this when
                        # inferring the polygon route from a sparse raw clause.
                        for _ in range(period[x]-1):
                            jopt=next((k for k in reversed(ns) if z in arcs[k]),None)
                            if jopt is None:ok=False;break
                            z=arcs[jopt][z]
                        close=lookup.get((z,x))
                        ok=ok and (close is None or w>>(2*close+1)&1 or any(k!=close and dom[k]&dom[close] for k in ns))
                elif t in (3,4):
                    ok=x<len(banks[t-3])
                    if ok:
                        m,k=banks[t-3][x];ok=k==0 and negative(m)&~w==0
                elif t==5:
                    m=x;ok=m.bit_length()<=528 and w==negative(m) and all(m&r for r in row_masks)
                    bans.add(m)
                else:raise ValueError(('invalid tag',j,t))
            if not ok:raise ValueError(('invalid proof row',j,t))
            words.append(w)
        if f.read(1):raise ValueError('trailing bytes')
    if words[root]!=1<<6:raise ValueError('final clause does not exclude original chart 3')
    print('count p0_5 (2^3) <=',len(bans),'rows',len(words),'tags',sorted(freq.items()),'antecedents',hints)
    print('receipt',hashlib.sha256(path.read_bytes()).hexdigest())
    return len(bans)
def main():
    p=argparse.ArgumentParser();p.add_argument('packet',type=Path);p.add_argument('left',type=Path);p.add_argument('right',type=Path)
    p.add_argument('--recheck-bank-dags',action='store_true');a=p.parse_args();replay(a.packet,[a.left,a.right],a.recheck_bank_dags)
if __name__=='__main__':main()
