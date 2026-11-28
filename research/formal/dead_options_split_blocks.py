"""Generate and serially kernel-check additional p2_5 split proofs.

The checked 144-option checkpoint is independent of these optional shards.
Prerequisites: p2_5 compact data and the backwards-trimmed depth-1 trace
from dead_options.cpp. All modules are generated under the selected work
directory. Each proof cites the actual geometric clause or an earlier
propositional proof; every root is exported as a mask exclusion.
"""
import argparse
from pathlib import Path
import os
import re
import subprocess
from tempfile import TemporaryDirectory
from time import monotonic

from dead_options import direct,source
from dead_options_rup import choose,emit,trace

HERE=Path(__file__).resolve().parent


def generate(work,base,trace_dir,size):
    t="p2_5"
    raw,targets=source(base,t)
    known={v+1 for v,_,_ in direct(raw,targets)}
    rules,roots=trace(trace_dir/(t+".trace"))
    selected,_=choose(rules,roots,known,1<<25)
    need=set()
    order=[]
    def visit(index,new):
        if index in need:return
        need.add(index);new.append(index)
        if index in rules:
            cl,hs,last=rules[index]
            if len(cl)==1 and -cl[0] in known:return
            for child,l in hs:visit(child,new)
            visit(last,new)
    for v in selected:
        new=[];visit(roots[v],new);order.append((v,sorted(new)))
    with TemporaryDirectory() as tmp:
        prev=Path.cwd();os.chdir(tmp)
        try:
            emit(t,base,trace_dir,1<<25)
            full=Path("DeadOptionsP25Split.lean").read_text()
        finally:os.chdir(prev)
    source_text=full.split("def options :")[0]
    positions=list(re.finditer(r"^private theorem c([0-9]+) ",source_text,re.M))
    decl={int(m[1]):source_text[m.start():positions[k+1].start() if k+1<len(positions) else len(source_text)]
          .replace("private theorem","theorem",1) for k,m in enumerate(positions)}
    work.mkdir(exist_ok=True,parents=True)
    mods=[]
    entries=[]
    for v,ids in order:
        for k in range(0,len(ids),size):
            block=ids[k:k+size]
            mod=f"DeadOptionsP25B{len(mods):03}"
            imports=("import "+mods[-1]) if mods else "import DeadOptionsP25\nimport DeadOptionsRup"
            lines=[imports,"","namespace Census.DeadOptions.P25.Expanded",
                   "open TrivialMask TrivialChain.p2_5 BitRup.Sparse",
                   "set_option Elab.async false","set_option maxRecDepth 100000",
                   "set_option maxHeartbeats 0",""]
            lines.extend(decl[j].strip()+"\n" for j in block)
            if roots[v] in block:
                lines.extend([f"theorem excludes{v-1} {{ids : List Nat}} (sol : ids ∈ fullSolutions problem) : {v-1} ∉ ids :=",
                              f"  from_clause (c{roots[v]} sol)",f"#print axioms excludes{v-1}"])
                entries.append((mod,v-1))
            lines+=["end Census.DeadOptions.P25.Expanded"]
            (work/(mod+".lean")).write_text("\n".join(lines)+"\n")
            mods.append(mod)
    final="DeadOptionsP25Expanded"
    vs="["+",".join(str(v) for _,v in entries)+"]"
    lines=[f"import {mods[-1]}","namespace Census.DeadOptions.P25.Expanded",
           "open TrivialMask TrivialChain.p2_5",f"def extras : List Nat := {vs}",
           "theorem excluded {ids : List Nat} (sol : ids ∈ fullSolutions problem) :",
           "    ∀ i ∈ extras, i ∉ ids := by","  unfold extras"]
    lines += [f"  apply excludes_cons (excludes{v} sol)" for _,v in entries]
    lines += ["  simp","def allOptions := P25.options ++ extras",
              "theorem count : allOptions.length=63 ∧ allOptions.Nodup := by decide +kernel",
              "theorem prune {ids : List Nat} (sol : ids ∈ fullSolutions problem) :",
              "    ∀ i ∈ allOptions, i ∉ ids := by","  intro i hi",
              "  rcases List.mem_append.mp hi with h | h","  · exact P25.excluded sol i h",
              "  · exact excluded sol i h","#print axioms prune","end Census.DeadOptions.P25.Expanded"]
    (work/(final+".lean")).write_text("\n".join(lines)+"\n")
    (work/"modules.txt").write_text("\n".join(mods+[final])+"\n")
    (work/"milestones.txt").write_text("\n".join(f"{m} {v}" for m,v in entries)+"\n")
    return mods+[final]


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--work",type=Path,default=HERE/".dead-options/p25-expand")
    p.add_argument("--base",type=Path,default=HERE/".trivial-search")
    p.add_argument("--trace",type=Path,default=HERE/".dead-options")
    p.add_argument("--lean",type=Path,default=HERE.parent/"lean-4.24.0-linux/bin/lean")
    p.add_argument("--dependency",type=Path,action="append",default=[])
    p.add_argument("--resume",action="store_true")
    a=p.parse_args()
    work=a.work.resolve();mods=generate(work,a.base.resolve(),a.trace.resolve(),96)
    deps=a.dependency or [HERE/x for x in [".dead-options",".trivial-search",".bit-rup-work",".trivial-prefix",
                                           ".finite-positive",".finite-new",".checked",".one-release"]]
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[work]+[d.resolve() for d in deps])))
    for m in mods:
        out=work/(m+".olean")
        if a.resume and out.exists():continue
        start=monotonic()
        subprocess.run([str(a.lean),"-j1","-M720","-s49152","--root=.","-o",str(out),m+".lean"],
                       check=True,cwd=work,env=env)
        print(m,round(monotonic()-start,1),"seconds",flush=True)


if __name__=="__main__":main()
