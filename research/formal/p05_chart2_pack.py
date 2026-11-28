"""Serialize, inspect and independently replay finite geometric deduction DAGs."""
import argparse
import hashlib
import json
import lzma
from pathlib import Path
import re
import struct
from p05_chart2_dag import originals,WIDTH,EXTRA
from p05_upper_sample import geometry

MAGIC=b"CGDAG001"
HERE=Path(__file__).resolve().parent

def variable(n):
    if n<0:raise ValueError("negative packet integer")
    size=(n.bit_length()+7)//8
    if size>=256:raise ValueError("oversized packet field")
    return bytes([size])+n.to_bytes(size,"little")

def write(path,keys,rules):
    with lzma.open(path,"wb",preset=6) as out:
        out.write(MAGIC+struct.pack("<I",len(keys)))
        for (m,b),r in zip(keys,rules,strict=True):
            if not 0<=b<256:raise ValueError("invalid bound")
            out.write(variable(m)+bytes([b])+variable(r))

def read(path,limit=None):
    with lzma.open(path,"rb") as f:
        if f.read(8)!=MAGIC:raise ValueError("unrecognized arithmetic DAG magic")
        count,=struct.unpack("<I",f.read(4))
        if limit is not None and limit>count:raise ValueError("prefix exceeds table")
        keys=[];rules=[]
        def integer():
            size=f.read(1)
            if not size:raise ValueError("truncated length")
            b=f.read(size[0])
            if len(b)!=size[0] or (b and not b[-1]):raise ValueError("noncanonical or truncated integer")
            return int.from_bytes(b,"little")
        for j in range(count):
            if limit is not None and j==limit:break
            seed=integer();bound=f.read(1)
            if not bound:raise ValueError("truncated bound")
            keys.append((seed,bound[0]));rules.append(integer())
        if len(keys)==count and f.read(1):raise ValueError("trailing records")
    return keys,rules

def replay(keys,rules):
    n,period,rows,arcs,lookup=geometry()
    off=set(EXTRA)
    for name in ("DeadOptionsP05","DeadOptionsP05Split"):
        s=(HERE/(name+".lean")).read_text()
        off.update(json.loads(re.search(r"^def options : List Nat := (\[[^\n]*\])",s,re.M)[1]))
    def digits(data,w,n):
        return [(data>>(w*j))%2**w for j in range(n)]
    for idx,((seed,bound),code) in enumerate(zip(keys,rules,strict=True)):
        def use(k,at):
            if k>=idx or keys[k][0]&~at:raise ValueError(("unsupported predecessor",idx,k))
            return keys[k][1]
        op=code%8;body=code>>3
        if op==0:ok=body in off and bool(seed>>body&1)
        elif op==1:
            a,b=digits(body,10,2);x=body>>20
            ok=a!=b and max(a,b)<len(arcs) and (seed>>a)&(seed>>b)&1 and x in arcs[a] and x in arcs[b]
        elif op in (2,3):
            w=body if op==2 else body>>(10+WIDTH)
            start=w%512;end=(w>>9)%512;path=digits(w>>21,10,(w>>18)%8);x=start
            ok=w>>(21+10*len(path))==0 and start<n and end<n and len(path)+1==period[start]
            for chart in path:
                ok=ok and chart<len(arcs) and seed>>chart&1 and x in arcs[chart]
                if not ok:break
                x=arcs[chart][x]
            ok=ok and x==end
            if op==2:ok=ok and (end,start) not in lookup
            else:
                j=body%1024;k=(body>>10)%2**WIDTH
                ok=ok and lookup.get((end,start))==j and use(k,seed|1<<j)<=bound
        elif op==4:ok=use(body,seed)<=bound
        elif op==5:
            r=body%32;refs=digits(body>>11,WIDTH,(body>>5)%64)
            ok=r<len(rows) and body>>(11+len(refs)*WIDTH)==0 and len(refs)==len(rows[r])
            ok=ok and sum(use(k,seed|1<<j) for k,j in zip(refs,rows[r],strict=True))<=bound
        elif op==6:ok=not body and bound>=1 and all(sum(seed>>j&1 for j in row)==1 for row in rows)
        else:ok=False
        if not ok:raise ValueError(("invalid rule",idx,op))
    return keys[-1]

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("output",type=Path);ap.add_argument("inputs",type=Path,nargs="*")
    ap.add_argument("--test-rejections",action="store_true")
    a=ap.parse_args()
    if a.inputs:
        k,r,_=originals(a.inputs)
        write(a.output,k,r)
        del k,r
    k,r=read(a.output);seed,upper=replay(k,r)
    if a.test_rejections:
        orig=r[-1]
        for corrupt in ((len(k)-1)*8+4,6):
            r[-1]=corrupt
            try:replay(k,r)
            except ValueError:pass
            else:raise ValueError("accepted corrupt terminal or self-reference")
        r[-1]=orig
    print(json.dumps(dict(keys=len(k),seed=str(seed),upper=upper,bytes=a.output.stat().st_size,
                    sha256=hashlib.sha256(a.output.read_bytes()).hexdigest()),sort_keys=True))
if __name__=="__main__":main()
