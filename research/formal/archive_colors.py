"""Exact bounded flag-language refinement across the original tagged archive.
Each step sorts complete integer tuples. No hash or point coordinate enters the
classification; each record is assigned the least color among all its flags.
Run after generate.py, using NumPy, from the formal directory.
"""
import argparse
import ast
from hashlib import sha256
from pathlib import Path
import re

from archive_positive import CASES
from three_cap_positive import lane, table_data

HERE = Path(__file__).resolve().parent


def archive_cases():
    runtime = (HERE / "RuntimeData.lean").read_text()
    for name in CASES:
        blocks = re.findall(r"^def m" + name[1:] + r"b\d+ : List Nat := (\[.*\])$", runtime, re.M)
        masks = [m for block in blocks for m in ast.literal_eval(block)]
        n,s1,s2,s3,tags,_,_,opts = table_data(name)
        machines = []
        for m in masks:
            domain = 0
            word = 0
            remaining = m
            while remaining:
                bit = remaining & -remaining
                d,v = opts[bit.bit_length()-1]
                if domain & d:
                    raise ValueError("overlapping endpoint domains")
                domain |= d
                word |= v
                remaining -= bit
            if domain != (1 << n)-1:
                raise ValueError("incomplete endpoint")
            machines.append((m,word))
        yield name,n,(s1,s2,s3),tags,machines


def main():
    import numpy as np
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--depth", type=int, default=64)
    args=parser.parse_args()
    tables = list(archive_cases())
    count=sum(n*len(machines) for _,n,_,_,machines in tables)
    color=np.empty(count,dtype=np.int32)
    ranks=np.empty((4,count),dtype=np.int32)
    starts=[]
    start=0
    for _,n,fixed,tags,machines in tables:
        lookup=[np.array([lane(v,q) for q in range(n)], dtype=np.int32) for v in fixed]
        observations=np.array([lane(tags,q)%7 for q in range(n)],dtype=np.int32)
        for _,word in machines:
            stop=start+n
            starts.append(start)
            color[start:stop]=observations
            ranks[0,start:stop]=[start+lane(word,q) for q in range(n)]
            for r,v in enumerate(lookup,1):
                ranks[r,start:stop]=start+v
            start=stop
    print(f"{len(starts)} literal records, {count} states",flush=True)
    for d in range(args.depth+1):
        minima=np.minimum.reduceat(color,starts)
        different=len(np.unique(minima))
        print("depth",d,"flag colors",int(color.max())+1,"distinct minima",different,flush=True)
        if different==len(starts):
            print("minimum labels little-endian int32 SHA-256",
                  sha256(minima.astype("<i4").tobytes()).hexdigest(),flush=True)
            return
        keys=[color,*(color[step] for step in ranks)]
        order=np.lexsort(tuple(keys[::-1]))
        changed=np.zeros(len(color),dtype=bool)
        for key in keys:
            sorted_key=key[order]
            changed[1:] |= sorted_key[1:] != sorted_key[:-1]
        next_color=np.empty_like(color)
        next_color[order]=np.cumsum(changed,dtype=np.int32)
        if int(next_color.max())==int(color.max()):
            print("stable color partition",flush=True)
            return
        color=next_color


if __name__=="__main__":
    main()
