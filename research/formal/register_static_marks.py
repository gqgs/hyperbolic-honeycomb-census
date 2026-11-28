"""Fixed vertex and edge-midpoint covers on the nineteen tables with realizable link types.

The projected endpoint for this calculation is the identity. The typed Lean
lifting theorem restores the actual unknown endpoint on the second edge end.
Only the literal fixed moves, tags and physical template graphs are read.
"""
from pathlib import Path
import re

from three_cap_positive import table_data, lane
from register_archive_quotients import pack
from register_template_marks import locate

HERE = Path(__file__).resolve().parent
TABLES = [(f,j) for f,count in ((0,6),(1,5),(2,6),(4,1),(5,1)) for j in range(count)]


def library():
    data=[]
    pattern=r"^def g(\d+) : Graph := ⟨(\d+),(\d+),(\d+),#\[([\d,]+)\]⟩$"
    for t,k,last,tags,edges in re.findall(pattern,(HERE/'RegisterMarkLibrary.lean').read_text(),re.M):
        if int(t)!=len(data):
            raise ValueError("Template ordering changed")
        n=int(last)+1
        steps=list(map(int,edges.split(',')))
        data.append((int(k),None,[lane(int(tags),x) for x in range(n)],
                     [[lane(z,x) for z in steps] for x in range(n)]))
    if len(data)!=17:
        raise ValueError("Expected 17 physical templates")
    return data


def parity(k,tags,edges):
    result={0:0}
    queue=[0]
    for i in queue:
        for r in (0,2,3):
            j=edges[i][r]
            value=result[i] ^ (r==0)
            if j in result:
                if result[j]!=value:
                    raise ValueError("No consistent edge-end coloring")
            else:
                result[j]=value
                queue.append(j)
    if len(result)!=len(tags):
        raise ValueError("Disconnected edge residue")
    return sum(result[j]<<j for j in range(len(tags)))


def covers(lib,name):
    n,s1,s2,s3,tag,_,_,_=table_data(name)
    fixed=[[x,lane(s1,x),lane(s2,x),lane(s3,x)] for x in range(n)]
    tags=[lane(tag,x) for x in range(n)]
    result=[]
    for k in (0,1):
        choices=[None]*n
        roots=[None]*n
        charts=[]
        for q in range(n):
            if choices[q] is not None:
                continue
            found=False
            for t,spec in enumerate(lib):
                if spec[0]!=k:
                    continue
                for i,tag in enumerate(spec[2]):
                    if tags[q]!=tag:
                        continue
                    img=locate(spec,fixed,tags,i,q)
                    if img is not None:
                        for j,x in enumerate(img):
                            if choices[x] is None:
                                choices[x]=len(charts)
                                roots[x]=j
                        charts.append((t,pack(img)))
                        found=True
                        break
                if found:
                    break
            if not found:
                raise ValueError((name,k,q))
        result.append((charts,pack(choices),pack(roots)))
    return result


def main():
    lib=library()
    directory=HERE/"RegisterStatic"
    directory.mkdir(exist_ok=True)
    ns="Census.RegisterMarks.Static"
    opts=["set_option maxRecDepth 100000","set_option maxHeartbeats 0","set_option Elab.async false"]
    cases=[]
    for f,j in TABLES:
        p=f"p{f}_{j}"
        name=f"S{f}H{j}"
        lines=["import RegisterStaticMarks","import RegisterMarkLibrary","import Tables","",
               "namespace "+ns+"."+name,*opts]
        for k,(ms,sel,root) in enumerate(covers(lib,p)):
            packed=",".join("⟨"+str(t)+","+str(v)+"⟩" for t,v in ms)
            lines.extend([f"def c{k} : Cover := ⟨#[{packed}],{sel},{root}⟩",
                          f"theorem pass{k} : ok library {p} {k} c{k} = true := by decide +kernel"])
        (directory/f"{name}.lean").write_text("\n".join(lines+["end "+ns+"."+name,""]))
        cases.append((name,p))
    colors=[parity(k,tags,edges) if k==1 else 0 for k,_,tags,edges in lib]
    lines=[f"import RegisterStatic.{name}" for name,_ in cases]+["","namespace "+ns,*opts,
        "open EndpointRegister","def color (t : Fin 17) : Nat := (#["+",".join(map(str,colors))+"] : Array Nat).getD t.val 0",
        "private theorem flips : (t : Fin 17) → (library t).omitted = 1 → switches (library t) (color t) = true"]
    for i,(k,*_) in enumerate(lib):
        if k==1:
            lines.append(f"  | ⟨{i},_⟩,_ => (by decide +kernel : switches (library {i}) (color {i}) = true)")
        else:
            lines.append(f"  | ⟨{i},_⟩,h => False.elim ((by decide : (library {i}).omitted ≠ 1) h)")
    lines+=["  | ⟨n+17,hn⟩,_ => False.elim (by omega)","def problem : Fin 19 → Problem"]
    lines += [f"  | ⟨{i},_⟩ => {p}" for i,(_,p) in enumerate(cases)]
    lines += ["  | ⟨n+19,hn⟩ => False.elim (by omega)",
              "def constructiveTables : List Problem := List.ofFn problem",
              "private theorem data : (i : Fin 19) → ∃ z o : Cover,",
              "    ok library (problem i) 0 z = true ∧ ok library (problem i) 1 o = true"]
    for i,(name,_) in enumerate(cases):
        lines.append(f"  | ⟨{i},_⟩ => ⟨{name}.c0,{name}.c1,{name}.pass0,{name}.pass1⟩")
    lines += ["  | ⟨n+19,hn⟩ => False.elim (by omega)",
        "theorem vertex_and_edge {p : Problem} (hp : p ∈ constructiveTables) {e : Nat}",
        "    (a : Accepted p e) (q : Fin p.n) : Nonempty (Located a library 0 q × Located a library 1 q) := by",
        "  obtain ⟨i,hi⟩ := List.mem_ofFn.mp hp","  subst p","  obtain ⟨z,o,hz,ho⟩ := data i",
        "  let A := readMap ho a q","  exact ⟨atVertex (readMap hz a q),atEdge A (color A.t) (flips A.t A.omitted)⟩",
        "#print axioms vertex_and_edge","end "+ns,""]
    (HERE/"RegisterStaticLibrary.lean").write_text("\n".join(lines))
    print("Reconstructed universal vertex and edge chart certificates on all 19 contributing tables.")


if __name__=="__main__":
    main()
