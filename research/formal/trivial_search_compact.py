"""Verify the exact option-only antecedent facts and build a small Lean replay.

Each literal ID is read directly from a DIMACS row.  An actual mask table is
used only for the blocker facts. Polygon witnesses are reconstructed from the
negative literals and their start flag, without the encoder's step graph.
"""
import argparse
from collections import Counter
import json
from pathlib import Path

from trivial_search import HERE,NAMES
from three_cap_positive import lane, table_data


def read_rows(path):
    head=None
    with path.open() as f:
        for line in f:
            if not line.strip() or line[0]=="c":
                continue
            if line.startswith("p cnf"):
                if head is not None:
                    raise ValueError("repeated DIMACS header")
                _,_,nv,nc=line.split()
                head=int(nv),int(nc)
                continue
            if head is None:
                raise ValueError("missing DIMACS header")
            row=list(map(int,line.split()))
            if row.pop()!=0 or any(not l or abs(l)>head[0] for l in row):
                raise ValueError("bad DIMACS literal")
            yield row
    if head is None:
        raise ValueError("missing DIMACS header")


class Verifier:
    def __init__(self,name,base):
        n,s1,_,_,_,order,self.rows,opts=table_data(name)
        self.n=n
        self.order=[lane(order,x) for x in range(n)]
        self.dom=[d for d,_ in opts]
        self.steps=[dict() for _ in opts]
        self.index=[{} for _ in range(n)]
        for i,(d,v) in enumerate(opts):
            for x in range(n):
                if d>>x&1:
                    z=lane(s1,lane(v,x))
                    if z in self.index[x]:
                        raise ValueError("ambiguous chart lookup")
                    self.index[x][z]=i
                    self.steps[i][x]=z
        self.bans=[int(line) for line in (base/f"{name}.masks").read_text().splitlines()]
        if sorted(set(self.bans))!=self.bans:
            raise ValueError("noncanonical blocker ordering")

    def verify(self,raw,fact):
        options=[-l-1 for l in raw if l<0]
        kind,k=fact
        if kind=="row":
            if not (0<=k<len(self.rows) and all(i+1 in raw for i in self.rows[k])):
                raise ValueError("incorrect row ID")
            return kind
        if kind=="clash":
            if len(options)!=2 or options[0]==options[1] or not 0<=k<self.n or not all(self.dom[i]>>k&1 for i in options):
                raise ValueError("unjustified incompatible charts")
            return kind
        if kind=="block":
            mask=sum(1<<i for i in set(options))
            if not (0<=k<len(self.bans) and self.bans[k]&mask==self.bans[k]):
                raise ValueError("incorrect blocker")
            return kind
        if kind!="path" or not 0<=k<self.n:
            raise ValueError("unexpected theory record")
        z=k
        for _ in range(self.order[k]-1):
            i=next((i for i in options if z in self.steps[i]),None)
            if i is None:
                raise ValueError("missing chart in witnessed polygon walk")
            z=self.steps[i][z]
        i=self.index[z].get(k)
        if i is None: return "missing"
        if i+1 in raw: return "force"
        if any(j!=i and self.dom[i]&self.dom[j] for j in options): return "forced_clash"
        raise ValueError("unjustified omitted polygon consequence")


def read_facts(path):
    with path.open() as f:
        for line in f:
            yield json.loads(line)


def main():
    pr=argparse.ArgumentParser(description=__doc__)
    pr.add_argument("tables",nargs="+",choices=NAMES)
    pr.add_argument("--base",type=Path,default=HERE/".trivial-search")
    args=pr.parse_args()
    for name in args.tables:
        verifier=Verifier(name,args.base)
        stats=Counter()
        for j,(raw,fact) in enumerate(zip(read_rows(args.base/f"{name}.compact.cnf"),
                read_facts(args.base/f"{name}.compact.facts"),strict=True)):
            try:
                stats[verifier.verify(raw,fact)]+=1
            except ValueError as exc:
                raise ValueError(f"{name}: clause {j}, {fact}: {exc}") from exc
        with (args.base/f"{name}.compact.cnf").open() as f:
            nv,nc=next(tuple(map(int,s.split()[2:])) for s in f if s.startswith("p cnf"))
        if nv!=len(verifier.dom) or nc!=sum(stats.values()):
            raise ValueError("stale DIMACS row or variable count")
        print(name,sum(stats.values()),dict(sorted(stats.items())),flush=True)


if __name__=="__main__":
    main()
