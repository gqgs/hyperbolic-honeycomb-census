"""Independent chart-3 quota cross-check against the original complete row tape.

Optionally find reusable earlier zero-subset certificates in already emitted
geometric DAGs. Record references depend on the supplied packet's digest.
"""
import argparse
from collections import Counter
import hashlib
import lzma
from pathlib import Path
from p05_chart2_packet import extract
from p05_chart2_pack import read
from p05_upper_python import Geometry
from p05_upper_sample import geometry, close

HERE=Path(__file__).resolve().parent


def states(geo,tape):
    output=[]
    pos=nodes=0
    def walk(state,depth):
        nonlocal pos,nodes
        if depth>len(geo.rows) or pos>=len(tape):
            raise ValueError("truncated or over-deep row packet")
        r=tape[pos]; pos+=1; nodes+=1
        if r==len(geo.rows):
            if not all((state[0]&row).bit_count()==1 for row in geo.row_masks):
                raise ValueError("terminal has undetermined original row")
            output.append(state[0]);return
        if r>len(geo.rows):
            raise ValueError("row out of bounds")
        row=geo.rows[r];w=(len(row)+7)//8
        if pos+w>len(tape):
            raise ValueError("truncated bitmap")
        flags=int.from_bytes(tape[pos:pos+w],"little");pos+=w
        if flags>>len(row):
            raise ValueError("row bitmap out of bounds")
        for j,i in enumerate(row):
            child=geo.add(state,i,geo.pairs)
            if bool(flags>>j&1)!=(child is not None):
                raise ValueError("unjustified retention or omission in original row")
            if child is not None: walk(child,depth+1)
    root=geo.add(geo.root,3,geo.pairs)
    if root is None: raise ValueError("invalid chart-3 root")
    walk(root,0)
    if pos!=len(tape) or len(set(output))!=len(output):
        raise ValueError("trailing input or duplicate root terminal")
    return nodes,output


def frontier(rows):
    for a in (95,97):
        for i in rows[12]:
            if i==323:
                for j in rows[15]:
                    yield (j,i,a,49,3)
            else:
                yield (i,a,49,3)
    yield (50,3)


def main():
    arg=argparse.ArgumentParser(description=__doc__)
    arg.add_argument("--row-packet",type=Path,default=HERE/"p05_upper_rows.bin.xz")
    arg.add_argument("--masks",type=Path,help="compare every root terminal with the independently verified positive bank")
    arg.add_argument("--shared",type=Path,action="append",default=[],help="checked or candidate zero keys to profile, in digest order")
    args=arg.parse_args()
    g=Geometry();g.precompute()
    tape=extract(lzma.decompress(args.row_packet.read_bytes()),g.rows,3)
    num,masks=states(g,tape)
    print("Original row tape:",num,"nodes;",len(masks),"distinct chart-3 terminal masks;",len(tape),"bytes")
    if args.masks:
        ext={int(x) for x in args.masks.read_bytes().splitlines() if int(x)&8}
        if set(masks)!=ext:raise ValueError("original packet and positive bank have different terminal masks")
        print("Exact equality with the positive bank restricted to chart 3")
    shared={}
    for path in args.shared:
        keys,rules=read(path)
        for j,(k,b) in enumerate(keys):
            if b==0:shared.setdefault(k,(path.name,j))
        print("Shared input:",path.name,len(keys),"records",hashlib.sha256(path.read_bytes()).hexdigest())
    gg=geometry()
    groups=Counter();samples=[];caps=[]
    for t in frontier(g.rows):
        seed=sum(1<<i for i in set(t))
        n=sum(m&seed==seed for m in masks)
        caps.append(n)
        if n:continue
        # Chart 351 is globally forced on this root, proved by P05Chart3Cut.
        _,expanded,why=close(seed|(1<<351),gg)
        if why is not None:
            groups["direct polygon or domain contradiction"]+=1
        elif shared:
            h=next((k for k in shared if k&expanded==k),None)
            if h is not None:
                groups["shared zero key after forcing"]+=1
                samples.append((t,shared[h]))
            else:groups["no direct or stored zero at seed"]+=1
        else:groups["open after direct geometry"]+=1
    if sum(caps[:63])!=2032 or sum(caps[63:126])!=864 or caps[-1]!=100:
        raise ValueError("terminal marginal counts differ from the kernel-checked quotas")
    print("Marginals (number, positive, largest, sum):",[(len(z),sum(bool(v) for v in z),max(z),sum(z)) for z in (caps[:63],caps[63:126],caps[-1:])])
    print("Zero quota profile:",dict(groups))
    for t,ref in samples[:3]:print("Example",t,ref)

if __name__=="__main__":main()
