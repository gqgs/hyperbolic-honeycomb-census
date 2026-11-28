"""Compile constructive collision or original-option witnesses for the 33 quotient dictionaries."""
import argparse
from collections import Counter
from pathlib import Path
import re
from physical_chart_tables import HERE, CAPSETS, Geometry, array


def tickets(g, labels, sides):
    words=[0]*30
    stats=Counter()
    for chart in g.charts:
        base,image=chart[0]
        a=g.flags[base][0]
        rows=[(x,y) for t,v in chart for x,y in ((labels[t],labels[v]),(labels[v],labels[t]))]
        seen={}
        for k,(x,y) in enumerate(rows):
            if x in seen and rows[seen[x]][1]!=y:
                token=1+2*(64*seen[x]+k)
                stats["collision"]+=1
                break
            seen[x]=k
        else:
            domain=sum(1<<x for x in seen)
            value=sum(rows[k][1]<<(9*x) for x,k in seen.items())
            token=2*sides[domain,value]
            stats["option"]+=1
        if token>=8192: raise ValueError('witness exceeds 13 bits')
        words[a]+=token<<(13*image)
    return words,stats


def proof_join(xs):
    if len(xs)==1:return xs[0]
    k=len(xs)//2
    return f"(block_join {proof_join(xs[:k])} {proof_join(xs[k:])})"


def generate(data_dir):
    tables=(HERE/"Tables.lean").read_text().splitlines()
    data=(data_dir/"LocalQuotientData.lean").read_text()
    src={};metrics={}
    prefix="GeometricPhysicalChartOpt"
    ns="Census.Geometry.Recovery.PhysicalChart.Options"
    open_ns="open Census.LocalLinkTables Census.LocalQuotient"
    nsubs=[6,5,6,16]
    for c,n in enumerate(nsubs):
        g=Geometry(CAPSETS[c])
        for j in range(n):
            tag=f"{c}_{j}";base=prefix+tag
            literal=next(l for l in tables if l.startswith(f'def p{tag} :'))
            options=[tuple(map(int,m)) for m in re.findall(r'⟨(\d+),(\d+)⟩',literal.split('#[')[1].split(']')[0])]
            sides={v:i for i,v in enumerate(options)}
            assert len(sides)==len(options) and sides
            word=int(re.search(rf'def data{tag} : Data := ⟨(0x[\da-f]+),',data)[1],16)
            words,counts=tickets(g,[(word>>(9*i))%512 for i in range(336)],sides)
            metrics[tag]=dict(counts)
            name=base+"Hints"
            src[name]="\n".join(["import GeometricPhysicalChartOptions","import LocalQuotientData","namespace "+ns,open_ns,
                    f"def hint{tag} (a : Fin 30) : Nat := ({array(map(hex,words))} : Array Nat)[a.val]!",
                    "end "+ns,""])
            args=f"{c} p{tag} data{tag}.code hint{tag}"
            deps=[]
            for gno in range(5):
                name=base+f"B{gno}"
                ss=["import "+base+"Hints","namespace "+ns,open_ns,
                    "set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 0"]
                for a in range(6*gno,6*gno+6):
                    atoms=[]
                    for k in range(0,336,48):
                        nm=f"ok{tag}_{a}_{k}";atoms.append(nm)
                        ss.append(f"private theorem {nm} : block (verify {args} {a}) {k} 48=true := by decide +kernel")
                    ss.append(f"theorem axisOK{tag}_{a} : block (verify {args} {a}) 0 336=true := {proof_join(atoms)}")
                ss.extend(["end "+ns,""])
                deps.append(name);src[name]="\n".join(ss)
            proof=f"∀ a image, Raw.allowed {c} a image=true → Collision (named {c} data{tag}.code a image) ∨ ∃ i, Represents p{tag} i (named {c} data{tag}.code a image)"
            l=[*("import "+m for m in deps),"import GeometricPhysicalChartSources","namespace "+ns,open_ns,
               f"private theorem passes{tag} : (a : Fin 30) → block (verify {args} a) 0 336=true",
               *(f"  | ⟨{a},_⟩ => axisOK{tag}_{a}" for a in range(30)),
               "  | ⟨k+30,h⟩ => by omega",
               f"theorem binds{tag} : {proof} := fun a image ok =>",
               f"  verified (vertexLaws {c}) (offsetLaws {c}) p{tag} data{tag}.code hint{tag} a image (passes{tag} a) ok",
               "end "+ns,""]
            src[base]="\n".join(l)
    l=[*(f"import {prefix}{c}_{j}" for c,n in enumerate(nsubs) for j in range(n)),"namespace "+ns,open_ns]
    pred="(a : Fin 30) → (image : Flag) → Raw.allowed (archive c) a image=true → Collision (named (archive c) (quotientData c j).code a image) ∨ ∃ i, Represents (original c j) i (named (archive c) (quotientData c j).code a image)"
    for c,n in enumerate(nsubs):
        pc=pred.replace("(archive c)",f"(archive {c})").replace("quotientData c","quotientData "+str(c)).replace("original c","original "+str(c))
        l.extend([f"private theorem all{c} : (j : Fin (subsets (archive {c})).length) → {pc}",
                  *(f"  | ⟨{j},_⟩ => binds{c}_{j}" for j in range(n))])
        if c==3:l.append("  | ⟨k+16,h⟩ => by change k+16<16 at h; omega")
    l.extend([f"theorem chart_option : (c : Fin 4) → (j : Fin (subsets (archive c)).length) → {pred}",
             *(f"  | ⟨{c},_⟩ => all{c}" for c in range(4)),"#print axioms chart_option","end "+ns,""])
    src["GeometricPhysicalChartDictionaries"]="\n".join(l)
    return src,metrics


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("directory",type=Path);p.add_argument("--quotient-data",type=Path,required=True)
    p.add_argument("--check",action="store_true")
    a=p.parse_args();sources,counts=generate(a.quotient_data)
    a.directory.mkdir(parents=True,exist_ok=True)
    for name,s in sources.items():
        f=a.directory/(name+".lean")
        if a.check:
            if f.read_text()!=s:raise ValueError(f"source mismatch {f}")
        elif not f.exists() or f.read_text()!=s:f.write_text(s)
    count=Counter()
    for group in counts.values():count.update(group)
    print(f"{len(counts)} original tables: {dict(count)}, {len(sources)} generated Lean modules")

if __name__=="__main__":main()
