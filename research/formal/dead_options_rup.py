"""Emit small Lean resolution proofs directly from trimmed single-option UCP traces.

The C++ trace supplies a schedule only. Literal elimination is checked by the
kernel, one proof term for each reason. The signed premises of a non-input
step are exactly the negation of the displayed learned clause.
"""
from argparse import ArgumentParser
from pathlib import Path
from dead_options import source,direct


def code(x):
    return 2*(abs(x)-1)+int(x>0)


def lean_clause(c):
    return "["+",".join(str(code(x)) for x in c)+"]"


def trace(path):
    learned,ends={},{}
    for line in path.read_text().splitlines():
        tag,*fields=line.split()
        vals=list(map(int,fields))
        if tag=="l":
            j=vals[0];k=vals.index(0)
            learned[j]=(vals[1:k],list(zip(vals[k+1:-1:2],vals[k+2:-1:2])),vals[-1])
        elif tag=="d":
            ends[vals[0]]=vals[1]
    return learned,ends


def choose(learned,ends,known,budget):
    costs={}
    for v,node in ends.items():
        if v in known:continue
        todo=[node];seen=set()
        while todo:
            j=todo.pop()
            if j in seen:continue
            seen.add(j)
            if j not in learned:continue
            cl,units,last=learned[j]
            if len(cl)==1 and -cl[0] in known:continue
            todo.extend([r for r,k in units]+[last])
        costs[v]=seen
    chosen=[];retained=set()
    while costs:
        v=min(costs,key=lambda v:(len(costs[v]-retained),v))
        if len(retained|costs[v])>budget:break
        retained|=costs.pop(v);chosen.append(v)
    return chosen,retained


def derive(clause,forced,known):
    term="empty"
    for k in reversed(clause):
        if k==forced:
            term=f"(keep {term})"
        else:
            assert k in known,(clause,forced,k)
            term=f"(discard t{code(k)} {term})"
    return term


def emit(table,folder,save,budget):
    source_rows,targets=source(folder,table)
    known={a+1 for a,_,_ in direct(source_rows,targets)}
    learned,ends=trace(save/(table+".trace"))
    selected,nodes=choose(learned,ends,known,budget)
    if not selected:
        print(table,"no extra unit in this budget");return
    name=table.replace("_","").upper()
    lines=[f"import DeadOptions{name}","import DeadOptionsRup","",
           f"namespace Census.DeadOptions.{name}.Split",f"open TrivialMask TrivialChain.{table} BitRup.Sparse",
           "set_option Elab.async false","set_option maxRecDepth 100000",
           "set_option maxHeartbeats 0",""]
    clauses={};names={}
    for j in sorted(nodes):
        tagname=f"c{j}"
        if j<len(source_rows):
            cl,tag,data=source_rows[j]
            if tag=="row":hint=f"(.row {data})"
            elif tag=="clash":hint=".clash"
            elif tag=="path":hint=f"(.polygon {data})"
            else:raise ValueError(tag)
            body=f"  geometric cleanOptions good_{table} index indexed {lean_clause(cl)} {hint} (by decide +kernel) sol"
        else:
            cl,units,final=learned[j]
            if len(cl)==1 and -cl[0] in known:
                body=f"  single_clause (excludes{-cl[0]-1} sol)"
            else:
                t=["by","  apply Classical.byContradiction","  intro no"]
                neg=set(cl)
                def typ(s):
                    return f"¬ BitRup.Lit (mask ids).testBit {code(s)}"
                for l in cl:
                    t.append(f"  have t{code(l)} : {typ(l)} := fun h => no ⟨{code(l)}, by decide, h⟩")
                for r,l in units:
                    assert l in clauses[r] and -l not in neg
                    term=derive(clauses[r],l,neg)
                    t.append(f"  have t{code(-l)} : {typ(-l)} := opposite (k := {code(l)}) ({term} ({names[r]} sol))")
                    neg.add(-l)
                term=derive(clauses[final],None,neg)
                t.append(f"  exact {term} ({names[final]} sol)")
                body="\n".join(t)
        clauses[j]=cl;names[j]=tagname
        lines += [f"private theorem {tagname} {{ids : List Nat}} (sol : ids ∈ fullSolutions problem) :",
                  f"    Satisfies (mask ids).testBit {lean_clause(cl)} :=",body,""]
    ids="["+",".join(str(v-1) for v in selected)+"]"
    lines+=[f"def options : List Nat := {ids}",
            "theorem excluded {ids : List Nat} (sol : ids∈fullSolutions problem) :",
            "    ∀ i ∈ options, i ∉ ids := by","  unfold options"]
    for v in selected:
        lines.append(f"  apply excludes_cons (from_clause (i := {v-1}) ({names[ends[v]]} sol))")
    lines += ["  simp","","#print axioms excluded",f"end Census.DeadOptions.{name}.Split"]
    path=Path(f"DeadOptions{name}Split.lean")
    path.write_text("\n".join(lines)+"\n")
    print(table,"extra",ids,"proof nodes",len(nodes),"bytes",path.stat().st_size,flush=True)


if __name__=="__main__":
    p=ArgumentParser(description=__doc__)
    p.add_argument("tables",nargs="+")
    p.add_argument("--dir",type=Path,default=Path(".trivial-search"))
    p.add_argument("--save",type=Path,default=Path(".dead-options"))
    p.add_argument("--budget",type=int,default=260)
    a=p.parse_args()
    for t in a.tables:emit(t,a.dir,a.save,a.budget)
