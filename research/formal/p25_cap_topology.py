"""Replay the 24863 subtree's node-ID cap without expanding the entire tree at once."""
from functools import lru_cache
from pathlib import Path
import argparse
import re

from p25_sparse_forest import ROOT, read


def generate(source, output, archive, cutoff=300, batch=18):
    _,_,ops,_,_=read(archive)
    zones={};owners={}
    for f in source.glob("P25Canonical51844K8SlimPart*.lean"):
        for k,body in re.findall(r"^def zone(\d+) : Region 30 \d+ := (.*)",f.read_text(),re.M):
            i=int(k);owners[i]=f.stem
            zones[i]=tuple(map(int,re.findall(r"\.graft shape(\d+)",body)))
    @lru_cache(None)
    def weight(i):
        return 1+sum(weight(c) for _,c in ops[i][1])
    nodes=set();pending=[24863]
    while pending:
        i=pending.pop()
        if i in nodes:continue
        nodes.add(i)
        if weight(i)>cutoff:pending.extend(zones[i])
    def evidence(i,root,holes):
        if i!=root and i in holes:return "t"+str(i)
        _,kids=ops[i]
        h="True.intro"
        for _,c in reversed(kids):
            h="⟨"+evidence(c,root,holes)+","+h+"⟩"
        return h
    output.mkdir(parents=True,exist_ok=True);mods=[];assigned={};order=sorted(nodes)
    for j in range(0,len(order),batch):
        selected=order[j:j+batch];m=f"P25CapTopology{j//batch:03}";deps={"P25CutTopology"};lines=[]
        for i in selected:
            assigned[i]=m;deps.add(owners[i])
            lines.append(f"theorem t{i} : IdRange.inside 24864 shape{i}=true :=")
            if weight(i)<=cutoff:
                lines.append("  by decide +kernel")
            else:
                holes=set(zones[i]);deps.update(assigned[x] for x in holes)
                lines.append(f"  CutTopology.good 24864 zone{i} (by decide +kernel) ({evidence(i,i,holes)})")
        content=[*("import "+d for d in sorted(deps-{m})),"namespace Census.TrivialForest.P25Canonical51844K8Slim",
            "set_option maxRecDepth 100000","set_option maxHeartbeats 0","set_option Elab.async false",
            *lines,"end Census.TrivialForest.P25Canonical51844K8Slim",""]
        (output/(m+".lean")).write_text("\n".join(content));mods.append(m)
    name="P25Bound24863";mod=assigned[24863]
    (output/(name+".lean")).write_text("\n".join(["import "+mod,"import trivial_search_global_scoped",
        "namespace Census.TrivialForest.P25Canonical51844K8Slim",
        "theorem scoped24863 (h : TrivialUpperTree.Universal p2_5 (P25SharedRup.table P25SharedRup.P0078.code) 135856) :",
        "    TrivialMask.count p2_5 (TrivialMask.mask D24863) ≤ 16880 :=",
        "  P25Scoped.bound D24863 shape24863 t24863 ok24863 h",
        "#print axioms scoped24863","end Census.TrivialForest.P25Canonical51844K8Slim",""]))
    mods.append(name)
    (output/"P25Cap.modules").write_text("\n".join(mods)+"\n")
    print(f"{len(nodes)} named topology checks in {len(mods)} modules, largest direct proof ≤{cutoff} nodes")


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("source",type=Path);p.add_argument("output",type=Path)
    p.add_argument("--forest",type=Path,default=ROOT/"p25_forest.xz")
    a=p.parse_args();generate(a.source,a.output,a.forest)
