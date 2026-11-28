"""Generate full chart-2 pair-branch Lean proof candidates as a stream.
The runs independently compute an upper bound without loading any accepted
record. They do not call the kernel. Use p05_chart2_zeros.py --upper --build to
compile the corresponding proof shards, allowing sufficient scratch space.
"""
import argparse
import hashlib
import json
import lzma
from pathlib import Path
import sys
from time import monotonic
from p05_chart2_zeros import UpperCube

class ProofStream:
    def __init__(self,path):
        self.length=0
        self.size=0
        self.digest=hashlib.sha256()
        self.out=lzma.open(path,"wb",preset=3) if path is not None else None
    def append(self,decl):
        b=decl.encode("utf-8")
        self.digest.update(b)
        if self.out:self.out.write(b)
        self.length+=1;self.size+=len(b)
    def __len__(self):return self.length
    def close(self):
        if self.out:self.out.close()

def build(i,folder):
    t=monotonic();options=[2,i]
    p=UpperCube(options)
    output=(folder/f"chart2x{i}.declarations.lean.xz") if folder else None
    stream=ProofStream(output)
    # Preserve the very first singleton witnesses inserted by the constructor.
    for d in p.seq:stream.append(d)
    p.seq=stream
    seed=0;s=p.g.root
    for k in options:
        seed|=1<<k;s=p.g.add(s,k,p.g.pairs)
    if s is None:raise ValueError("inconsistent initial pair")
    try:n,_,end=p.visit(s,seed)
    finally:stream.close()
    result=dict(options=options,seed=str(seed),upper=n,last=end,declarations=len(stream),utf8_bytes=stream.size,
                declaration_sha256=stream.digest.hexdigest(),tree=dict(p.stats))
    if output:result["compressed_bytes"]=output.stat().st_size
    print(json.dumps(result,sort_keys=True),flush=True)
    print("elapsed seconds",round(monotonic()-t),file=sys.stderr,flush=True)

if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("branch",nargs="*",type=int,default=[50,51])
    ap.add_argument("--output",type=Path,help="optional directory for compressed replay declarations")
    a=ap.parse_args()
    if a.output:a.output.mkdir(parents=True,exist_ok=True)
    if any(i not in (50,51) for i in a.branch):ap.error("choose 50 or 51")
    for i in a.branch:build(i,a.output)
