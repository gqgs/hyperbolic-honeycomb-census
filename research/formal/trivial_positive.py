"""Certify positive masks with option-bit columns and reusable polygon supports.

The input lists are raw, distinct, sorted decimal option masks as produced
by the independent private enumerator. This checker does not perform a
search for masks. It reads the literal problem tables and never uses a
claimed orbit count to establish acceptance.
"""
import argparse
from collections import defaultdict
import hashlib
import json
from pathlib import Path
from three_cap_positive import table_data, lane

HERE = Path(__file__).resolve().parent
NAMES = ("p0_5","p1_4","p2_5")


def require(p, message):
    if not p:
        raise ValueError(message)


def bits(m):
    while m:
        b=m & -m
        yield b.bit_length()-1
        m-=b


def check(name, path):
    n,s1,s2,s3,tags,orders,rows,opts=table_data(name)
    raw=path.read_bytes()
    masks=list(map(int,raw.splitlines()))
    require(len(masks)>0 and all(0<m<1<<len(opts) for m in masks) and
            all(a<b for a,b in zip(masks,masks[1:])),"invalid or duplicate mask")
    partial=[bytearray((len(masks)+7)//8) for _ in opts]
    for j,m in enumerate(masks):
        for i in bits(m):
            partial[i][j>>3] |= 1<<(j%8)
    cols=[int.from_bytes(col,'little') for col in partial]
    allmask=(1<<len(masks))-1
    incidence=[[] for _ in range(n)]
    order=[lane(orders,x) for x in range(n)]
    for i,(d,w) in enumerate(opts):
        require(d>>n==0 and w>>(9*n)==0,"out-of-range chart")
        for x in range(n):
            y=lane(w,x)
            if not (d>>x)&1:
                require(y==0,"unclean off-domain lane")
                continue
            a,b=lane(s2,x),lane(s3,x)
            require(max(y,a,b)<n and all((d>>z)&1 for z in (y,a,b)) and lane(w,y)==x and
                    lane(tags,y)==lane(tags,x) and lane(w,a)==lane(s2,y) and
                    lane(w,b)==lane(s3,y),"static chart failure")
            successor=lane(s1,y)
            require(successor<n,"rank-one successor outside the table")
            incidence[x].append((i,successor))
    by_flag={tuple(i for i,_ in row) for row in incidence}
    require(all(tuple(sorted(row)) in by_flag for row in rows),"table row has no matching flag")
    require({i for row in rows for i in row}==set(range(len(opts))),"unused option")
    for x,entries in enumerate(incidence):
        seen=0
        for i,_ in entries:
            require(not (seen&cols[i]),"overlapping selected options")
            seen |= cols[i]
        require(seen==allmask,"uncovered flag")
    supports={}
    chains=[]
    alternatives=[]
    for x in range(n):
        by_support={}
        def visit(y,remaining,candidates,trace):
            if not remaining:
                require(y==x,"nonreturning polygon")
                key=tuple(sorted(set(trace)))
                require(key not in by_support,"two path orders share a support at one flag")
                by_support[key]=tuple(trace)
                return
            for i,z in incidence[y]:
                subset=candidates & cols[i]
                if subset:
                    visit(z,remaining-1,subset,trace+(i,))
        visit(x,order[x],allmask,())
        ids=[]
        seen=0
        for key,trace in sorted(by_support.items()):
            j=supports.setdefault(key,len(supports))
            ids.append(j)
            b=allmask
            for k in key:
                b &= cols[k]
            require(not (seen&b),"support certificates overlap")
            seen |= b
            chains.append((x,j,trace))
        require(seen==allmask,"missing polygon support")
        alternatives.append(ids)
    support_list=list(supports)
    summary=dict(problem=name,rows=len(masks),flags=n,options=len(opts),supports=len(supports),
        supported_flag_pairs=len(chains),witness_steps=sum(len(tr) for x,s,tr in chains),
        direct_steps=len(masks)*sum(order),mask_sha256=hashlib.sha256(raw).hexdigest())
    return summary,(n,opts,masks,cols,incidence,alternatives,support_list,chains)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input",type=Path,default=HERE/".trivial-search")
    parser.add_argument("--problem",choices=NAMES)
    args=parser.parse_args()
    for name in ([args.problem] if args.problem else NAMES):
        print(json.dumps(check(name,args.input/(name+".masks"))[0]),flush=True)
