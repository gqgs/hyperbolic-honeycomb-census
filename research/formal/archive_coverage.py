"""Find positive-rank projections witnessing equivalence to an original named record.

Inputs for the three large tables are the actual bit columns of the checked
positive certificates. One row in the witness stream stores a target archive
position and the image of flag zero. No numerical color key is used.
"""
from collections import Counter,deque
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
import argparse
import ast
import lzma
import re

from archive_positive import CASES
from three_cap_positive import table_data,lane

HERE=Path(__file__).resolve().parent
BIG={"p0_5":28354,"p1_4":29160,"p2_5":31912}
SMALL={"p0_1":"OneCapPositive","p0_2":"Proper0H2","p0_3":"Conjugate0H3Ordered","p0_4":"Conjugate0H4Ordered",
       "p1_1":"Proper1H1","p1_2":"Proper1H2","p1_3":"Proper1H3","p2_1":"ThreeCapPositive",
       "p2_2":"Proper2H2","p2_3":"Conjugate2H3Ordered","p2_4":"Conjugate2H4Ordered"}
NAMES=[f"p{c}_{s}" for c,last in [(0,5),(1,4),(2,5),(4,0),(5,0)] for s in range(last+1)]


def bits(x):
    while x:
        b=x&-x;x-=b;yield b.bit_length()-1


@lru_cache(None)
def table(name):return table_data(name)


def marks(name,dirs):
    if name in BIG:
        count=BIG[name]
        mod=f"TrivialPositive{name.upper().replace('_','')}N{count}Columns.lean"
        choices=[d/mod for d in dirs]+[HERE/f".trivial-positive/p{name[1]}"/mod]
        f=next((q for q in choices if q.is_file()),None)
        if f is None:raise FileNotFoundError(mod)
        rows=[0]*count;covered=0
        for lo,hi,vals in re.findall(r"^private def columnsPart(\d+)_(\d+) .*? := \(#\[([^\]]+)\]",f.read_text(),re.M):
            a,b=int(lo),int(hi);cs=[int(v,0) for v in vals.split(",")]
            if len(cs)!=b-a or covered!=a:raise ValueError("malformed source column range")
            covered=b
            for i,v in enumerate(cs,a):
                if v>>count:raise ValueError("column has an unregistered high bit")
                value=1<<i
                # Extract by byte to avoid quadratic copying of 31,912-bit integers.
                for j,c in enumerate(v.to_bytes((count+7)//8,"little")):
                    for k in bits(c):rows[8*j+k]|=value
        if covered!=len(table(name)[-1]):raise ValueError("incomplete column table")
        return rows
    if name in SMALL:
        f=HERE/(SMALL[name]+".lean")
        xs=ast.literal_eval(re.search(r"^def markings : List \(List Nat\) := (\[.*\])$",f.read_text(),re.M)[1])
        return [sum(1<<i for i in l) for l in xs]
    # The five full-stabilizer tables have ten cases altogether. These lists
    # consist of distinct previously validated masks and saturate FullLink.count*.
    return named()[name]


@lru_cache(None)
def named():
    text=(HERE/"RuntimeData.lean").read_text()
    return {n:[v for line in re.findall(r"^def m"+n[1:]+r"b\d+ : List Nat := (\[.*\])$",text,re.M)
                 for v in ast.literal_eval(line)] for n in CASES}


@lru_cache(None)
def positive(name):
    n,s1,s2,s3,t,*_=table(name)
    return (tuple(tuple(lane(v,x) for x in range(n)) for v in (s1,s2,s3)),
            tuple(lane(t,x)%7 for x in range(n)))


def projections(source,target):
    ss,st=positive(source);ts,tt=positive(target)
    for b in range(len(tt)):
        if st[0]!=tt[b]:continue
        seen=[-1]*len(st);seen[0]=b;todo=deque([0]);ok=True
        while todo and ok:
            x=todo.popleft();y=seen[x]
            for s,t in zip(ss,ts):
                i,j=s[x],t[y]
                if seen[i]<0:
                    if st[i]!=tt[j]:ok=False;break
                    seen[i]=j;todo.append(i)
                elif seen[i]!=j:ok=False;break
        if ok:
            if min(seen)<0 or len(set(seen))!=len(tt):
                raise ValueError("local action disconnected or projection not onto")
            yield b,seen


def signatures(source,target,h):
    n,*_,opts=table(source)
    a=[sum(h[lane(v,x)]<<(9*x) for x in bits(d)) for d,v in opts]
    pre=[[] for _ in range(table(target)[0])]
    for x,u in enumerate(h):pre[u].append(x)
    b=[sum(lane(v,u)<<(9*x) for u in bits(d) for x in pre[u]) for d,v in table(target)[-1]]
    return a,b


def combine(ids,entries):
    value=0
    for i in ids:value|=entries[i]
    return value


def generate(names,dirs):
    targets=named();targetids={n:[list(bits(m)) for m in ms] for n,ms in targets.items()}
    offsets={};offset=0
    for n in CASES:offsets[n]=offset;offset+=len(targets[n])
    if offset>=1<<14:raise ValueError("target index exceeds packet field")
    packet=bytearray();found_all=True
    for s in names:
        rows=marks(s,dirs);ids=[list(bits(m)) for m in rows];answers=[None]*len(ids)
        taken=Counter();nmap=0
        for t in CASES:
            if t.split("_")[0]!=s.split("_")[0]:continue
            for root,h in projections(s,t):
                nmap+=1;a,b=signatures(s,t,h)
                lookup={combine(z,b):i for i,z in enumerate(targetids[t])}
                if len(lookup)!=len(targetids[t]):raise ValueError("duplicate named endpoint in one table")
                for i,z in enumerate(ids):
                    if answers[i] is not None:continue
                    j=lookup.get(combine(z,a))
                    if j is not None:
                        answers[i]=offsets[t]+j+(root<<14);taken[t]+=1
        missing=[j for j,x in enumerate(answers) if x is None]
        found_all=found_all and not missing
        print(s,len(ids),"source markings;",nmap,"projections; unmatched",len(missing),
              "first",missing[:5],dict(taken),flush=True)
        for b in answers:packet.extend((0xffffff if b is None else b).to_bytes(3,"little"))
    return bytes(packet),found_all


def main():
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument("--table",choices=NAMES,action="append")
    a.add_argument("--positive-dir",type=Path,action="append",default=[])
    a.add_argument("--output",type=Path)
    args=a.parse_args();raw,ok=generate(args.table or NAMES,args.positive_dir)
    data=lzma.compress(raw,preset=6)
    print(len(raw)//3,"records",len(data),"compressed bytes",sha256(data).hexdigest(),
          "complete" if ok else "partial")
    if args.output:args.output.write_bytes(data)


if __name__=="__main__":main()
