"""Search the three trivial-subgroup tables straight from their packed Lean literals.

C++ enumerates positive assignments by colored flag walks and disjoint edge
rows. Output is one decimal option mask per line in increasing integer order.
The search consumes no SAT clauses, archived solutions or symmetry orbits.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import argparse
import hashlib
import os
import struct
import subprocess

from three_cap_positive import lane, table_data


HERE=Path(__file__).resolve().parent
NAMES=("p0_5","p1_4","p2_5")


def decoded(name):
    n,s1,s2,s3,tags,orders,rows,opts=table_data(name)
    yield (n,len(rows),len(opts))
    for word in (s1,s2,s3,tags,orders):
        yield tuple(lane(word,x) for x in range(n))
    anchors=[next(x for x in range(n) if all(opts[i][0]>>x&1 for i in row)) for row in rows]
    groups=[{j for j,row in enumerate(rows) if i in row} for i in range(len(opts))]
    for i,(domain,word) in enumerate(opts):
        flags=[x for x in range(n) if domain>>x&1]
        if groups[i]!={j for j,x in enumerate(anchors) if domain>>x&1}:
            raise ValueError("Incorrect row incidence in literal table")
        yield (sum(1<<j for j in groups[i]),len(flags),*(y for x in flags for y in (x,lane(word,x))))


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("tables",nargs="*",default=NAMES)
    p.add_argument("--output",type=Path,default=HERE/".trivial-search")
    args=p.parse_args()
    args.output.mkdir(parents=True,exist_ok=True)
    with TemporaryDirectory(prefix="trivial-census-") as tmp:
        base=Path(tmp)
        exe=base/"search"
        subprocess.run([os.environ.get("CXX","c++"),"-std=c++17","-O3","-Wall","-Wextra",
                        str(HERE/"trivial_search.cpp"),"-o",str(exe)],check=True)
        for name in args.tables:
            if name not in NAMES:
                raise ValueError(name)
            start=monotonic()
            raw=base/(name+".rows")
            lines="".join(" ".join(map(str,line))+"\n" for line in decoded(name))
            subprocess.run([str(exe),str(raw)],input=lines,text=True,check=True)
            masks=[]
            for record in struct.iter_unpack("<30H",raw.read_bytes()):
                masks.append(sum(1<<i for i in set(record)))
            masks.sort()
            if len(masks)!=len(set(masks)):
                raise ValueError("Duplicate full option mask")
            data="".join(str(u)+"\n" for u in masks).encode()
            f=args.output/(name+".masks")
            temporary=f.with_suffix(".tmp")
            temporary.write_bytes(data)
            temporary.replace(f)
            print(name,len(masks),hashlib.sha256(data).hexdigest(),f"{monotonic()-start:.2f} sec",flush=True)


if __name__=="__main__":
    main()
