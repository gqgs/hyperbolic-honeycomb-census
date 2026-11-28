"""Trim both the quantitative row DAG and the RUP DAG to the empty-seed theorem.

All clause, node and hint numbers in the result are dense and strictly backward.
The independent verifier checks the rewritten evidence from the actual chart table.
"""
from argparse import ArgumentParser
from array import array
import json
import lzma
from pathlib import Path

from three_cap_positive import table_data
from trivial_search_check_upper import input_bytes


class Reader:
    def __init__(self, data, magic):
        if not data.startswith(magic):
            raise ValueError("incorrect proof file version")
        self.data = data
        self.pos = len(magic)

    def get(self):
        v = bit = 0
        while True:
            b = self.data[self.pos]
            self.pos += 1
            v |= (b & 127) << bit
            if b<128:
                return v
            bit += 7
            if bit>35:
                raise ValueError("bad integer")

    def seq(self):
        return [self.get() for _ in range(self.get())]


def put(dest,n):
    if n<0:
        raise ValueError("missing remapped reference")
    while n>=128:
        dest.append(128 | (n&127))
        n >>= 7
    dest.append(n)


def putseq(dest,xs):
    put(dest,len(xs))
    for x in xs:
        put(dest,x)


def roots(rd,rows):
    tag=rd.get()
    seed=rd.seq()
    if tag==0:
        choices=[(rd.get(),rd.get()) for _ in range(rd.get())]
        return tag,seed,0,choices
    if tag==1:
        r=rd.get()
        choices=[(rd.get(),rd.get()) for _ in rows[r]]
        return tag,seed,r,choices
    raise ValueError("unexpected node tag")


def baseids(path):
    seen=set()
    with lzma.open(path,"rb") as src:
        for line in src:
            row,_,_=json.loads(line)
            mask=sum(1<<(2*(abs(x)-1)+int(x>0)) for x in set(row))
            if mask not in seen:
                seen.add(mask)
                yield line


def trim(name,source,dest):
    dest.mkdir(parents=True,exist_ok=True)
    path=source/name
    out=dest/name
    srcbase=Path(str(path)+".inputs.xz")
    nb=sum(1 for _ in baseids(srcbase))
    cnf=input_bytes(Path(str(path)+".rup"))
    rows=table_data(name)[-2]
    rawtree=input_bytes(Path(str(path)+".tree"))
    rup=Reader(cnf,b"CRUP1")
    tree=Reader(rawtree,b"CROW1")
    starts,hintpos=array('I'),array('I')
    while rup.pos<len(cnf):
        starts.append(rup.pos)
        rup.seq()
        hintpos.append(rup.pos)
        rup.seq()
    trees=array('I')
    while tree.pos<len(rawtree):
        trees.append(tree.pos)
        roots(tree,rows)
    if not trees:
        raise ValueError("empty arithmetic proof")
    needed=bytearray(nb+len(starts))
    reachable=bytearray(len(trees))
    reachable[-1]=1
    for j in range(len(trees)-1,-1,-1):
        if not reachable[j]:
            continue
        tree.pos=trees[j]
        tag,_,_,children=roots(tree,rows)
        for mode,ref in children:
            if tag==0:
                if ref:needed[ref-1]=1
            elif mode==0:
                needed[ref]=1
            else:
                if ref>=j:raise ValueError("forward row-tree edge")
                reachable[ref]=1
    for j in range(len(starts)-1,-1,-1):
        if needed[nb+j]:
            rup.pos=hintpos[j]
            for k in rup.seq():
                if k>=nb+j:
                    raise ValueError("forward RUP reference")
                needed[k]=1
    rename=array('i',[-1])*len(needed)
    nodes=array('i',[-1])*len(trees)
    nxt=0
    for j,mark in enumerate(needed):
        if mark:rename[j]=nxt;nxt+=1
    nxt=0
    for j,mark in enumerate(reachable):
        if mark:nodes[j]=nxt;nxt+=1
    with lzma.open(str(out)+".inputs.xz","wb",preset=6) as target:
        for j,original in enumerate(baseids(srcbase)):
            if needed[j]:
                target.write(original)
    rewritten=bytearray(b"CRUP1")
    for j,pos in enumerate(starts):
        if needed[nb+j]:
            rup.pos=pos
            putseq(rewritten,rup.seq())
            putseq(rewritten,[rename[k] for k in rup.seq()])
    Path(str(out)+".rup.xz").write_bytes(lzma.compress(rewritten,preset=6))
    rewritten=bytearray(b"CROW1")
    for j,pos in enumerate(trees):
        if not reachable[j]:
            continue
        tree.pos=pos
        tag,seed,r,children=roots(tree,rows)
        put(rewritten,tag)
        putseq(rewritten,seed)
        put(rewritten,len(children) if tag==0 else r)
        for mode,ref in children:
            put(rewritten,mode)
            if tag==0:put(rewritten,rename[ref-1]+1 if ref else 0)
            elif mode==0:put(rewritten,rename[ref])
            else:put(rewritten,nodes[ref])
    Path(str(out)+".tree.xz").write_bytes(lzma.compress(rewritten,preset=6))
    print(name,"retained",sum(needed[:nb]),"of",nb,"inputs,",sum(needed[nb:]),"of",len(starts),
          "RUP steps and",sum(reachable),"of",len(trees),"row nodes",flush=True)


if __name__=="__main__":
    p=ArgumentParser(description=__doc__)
    p.add_argument("name",choices=("p0_5","p1_4","p2_5"))
    p.add_argument("source",type=Path)
    p.add_argument("output",type=Path)
    a=p.parse_args()
    trim(a.name,a.source,a.output)
