"""Find exact color-preserving flag/option permutations of the three fixed tables.

Positive solution masks are never used. The three involutions connect the
flag graph (checked); a root flag image therefore determines an automorphism.
Options are matched by their complete domain and endpoint on that domain.
Output is a diagnostic finite reduction, separate from the Lean exclusions.
"""
import json
import lzma
import re
from pathlib import Path
from three_cap_positive import table_data,lane

HERE=Path(__file__).resolve().parent


def automorphisms(table):
    n,r1,r2,r3,tags,ranks,_,opts=table_data(table)
    graph=[(lane(r1,x),lane(r2,x),lane(r3,x)) for x in range(n)]
    color=[(lane(tags,x),lane(ranks,x)) for x in range(n)]
    option=[tuple((x,lane(chart,x)) for x in range(n) if dom>>x&1) for dom,chart in opts]
    inverse={a:i for i,a in enumerate(option)}
    assert len(inverse)==len(option)
    result=[]
    for root in range(n):
        if color[root]!=color[0]:continue
        f=[-1]*n;f[0]=root;queue=[0];ok=True
        for x in queue:
            if color[x]!=color[f[x]]:ok=False;break
            for u,v in zip(graph[x],graph[f[x]]):
                if f[u]==-1:f[u]=v;queue.append(u)
                elif f[u]!=v:ok=False;break
            if not ok:break
        if not ok:continue
        if len(queue)!=n:raise ValueError("flag graph disconnected")
        if len(set(f))!=n:continue
        p=[inverse.get(tuple(sorted((f[x],f[y]) for x,y in chart))) for chart in option]
        if None in p:continue
        assert len(set(p))==len(option)
        result.append(p)
    return result


def certified(table):
    suffix=table.replace("_","").upper()
    source=(HERE/f"DeadOptions{suffix}.lean").read_text()
    opts=lambda text, name: {int(k) for k in re.search(r"def "+name+r" : List Nat := \[(.*?)\]",text)[1].split(",")}
    known=opts(source,"options")
    if suffix=="P25":
        with lzma.open(HERE/"dead_options_p25_split_sources.jsonl.xz","rt") as inp:
            final=next(text for name,text in map(json.loads,inp) if name=="DeadOptionsP25Expanded")
        known |= opts(final,"extras")
    if suffix=="P05":
        known |= opts((HERE/"DeadOptionsP05Split.lean").read_text(),"options")
    return known


def main():
    manifest=json.loads((HERE/"dead_options_manifest.json").read_text())
    for table,rec in manifest["tables"].items():
        group=automorphisms(table)
        dead={j-1 for j in rec["goals"]};orbits=[]
        for i in sorted(dead):
            if any(i in o for o in orbits):continue
            orb={p[i] for p in group}
            assert i in orb and orb<=dead
            orbits.append(orb)
        known=certified(table)
        assert known<=dead and all(not (o&known) or o<=known for o in orbits)
        residual=[(min(o),len(o)) for o in orbits if not o&known]
        print(table,"remaining orbit (representative,size)",residual)
        print(table,"flag automorphisms",len(group),"dead orbits",len(orbits),
              "orbit sizes",[len(o) for o in orbits],
              "representatives",[min(o) for o in orbits])
if __name__=="__main__":main()
