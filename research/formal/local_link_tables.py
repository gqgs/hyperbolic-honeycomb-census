"""Generate the six physical flag-graph rows and prove their archive-coordinate laws."""
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from audit_geometry import CAPSETS,Geometry

def word(xs):
    return sum(x << (9*i) for i, x in enumerate(xs))

def scalar(values):
    return "#[" + ",".join(map(str, values)) + "]"

def hexwords(rows):
    return scalar(hex(word(xs)) for xs in rows)

def lit(rows):
    return "[" + ",".join(map(str, rows)) + "]"

def graph_data(geos):
    lines = ["import LinkData", "import Finite", "", "namespace Census.LocalLinkTables",
             "abbrev Flag := Fin 336", "abbrev Case := Fin 6", "abbrev Rank := Fin 3", ""]
    for c, g in enumerate(geos):
        gws = [*(list(t) for t in zip(*g.flags)),g.s1,g.s2,g.s3,g.tags]
        lines.append(f"private def words{c} : Array Nat := {hexwords(gws)}")
    def by_case(fn):
        return "\n".join(f"  | ⟨{c},_⟩ => {fn(c)}" for c in range(6))
    lines.extend(["", "private def words : Case → Array Nat", by_case(lambda c:f"words{c}"),
        "def vertices : Case → Array Links.V",by_case(lambda c:f"Links.vs{c}"),
        "def faces : Case → List Links.Face",by_case(lambda c:f"Links.fs{c}"),
        "def corners (c : Case) (j : Flag) (k : Fin 3) := slot ((words c)[k.val]!) j.val",
        "def step (c : Case) (r : Rank) (j : Flag) : Flag := Fin.ofNat 336 (slot ((words c)[3+r.val]!) j.val)",
        "def tag (c : Case) (j : Flag) : Fin 7 := Fin.ofNat 7 (slot ((words c)[6]!) j.val)",
        "end Census.LocalLinkTables", ""])
    return "\n".join(lines)

def row_data(geos):
    rows=["import LocalLinkData","","namespace Census.LocalLinkTables"]
    for c,g in enumerate(geos):
        faces=sorted({tuple(sorted(t)) for t in g.flags})
        fs={t:i for i,t in enumerate(faces)}
        vals=[[fs[tuple(sorted(t))] for t in g.flags]]
        vals.extend([[sorted(t).index(t[i]) for t in g.flags] for i in range(3)])
        rows.append(f"private def rows{c} : Array Nat := {hexwords(vals)}")
    rows+=["private def rowData : Case → Array Nat",*(f"  | ⟨{c},_⟩ => rows{c}" for c in range(6)),
       "def faceNum (c : Case) (x : Flag) := slot ((rowData c)[0]!) x.val",
       "def facePerm (c : Case) (x : Flag) (i : Rank) : Rank := Fin.ofNat 3 (slot ((rowData c)[1+i.val]!) x.val)",
       "end Census.LocalLinkTables",""]
    return "\n".join(rows)

def row_proofs(out):
    from shutil import copyfile
    out.mkdir(parents=True,exist_ok=True)
    for name in ["LocalLinkGraph","LocalLinkRowCheck","LocalLinkPhysical"]:
        if HERE.resolve()!=out.resolve():
            copyfile(HERE/(name+".lean"),out/(name+".lean"))
    order=["LocalLinkData","LocalLinkRowData","LocalLinkRowCheck"]
    for c in range(6):
        base=f"LocalLinkRow{c}"
        parts=[]
        for lo in range(0,336,48):
            m=base+f"B{lo:03}"
            lines=["import LocalLinkRowCheck","namespace Census.LocalLinkTables",
                "set_option maxRecDepth 100000","set_option maxHeartbeats 0"]
            for x in range(lo,lo+48,6):
                name=f"row{c}_{x}";parts.append((x,6,name))
                lines.append(f"theorem {name} : block (rowTest {c}) {x} 6=true := by decide +kernel")
            lines+=["end Census.LocalLinkTables",""]
            (out/(m+".lean")).write_text("\n".join(lines));order.append(m)
        mods=[base+f"B{k:03}" for k in range(0,336,48)]
        lines=[*("import "+m for m in mods),"namespace Census.LocalLinkTables"]
        while len(parts)>1:
            nxt=[]
            for j in range(0,len(parts),2):
                x,a,u=parts[j]
                if j+1==len(parts):nxt.append(parts[j]);continue
                _,b,v=parts[j+1];name=f"joinRow{c}_{x}_{a+b}"
                lines.append(f"private theorem {name} : block (rowTest {c}) {x} {a+b}=true := @block_join (rowTest {c}) {x} {a} {b} {u} {v}")
                nxt.append((x,a+b,name))
            parts=nxt
        lines.extend([f"theorem rows{c} (x : Flag) : RowLaw {c} x :=",
             f"  of_decide_eq_true (by simpa [rowTest] using block_at {parts[0][2]} x.val (by omega) (by omega))",
             "end Census.LocalLinkTables",""])
        (out/(base+".lean")).write_text("\n".join(lines));order.append(base)
    m="LocalLinkRows"
    lines=[*(f"import LocalLinkRow{c}" for c in range(6)),"namespace Census.LocalLinkTables",
        "theorem rawRows : (c : Case) → ∀ x, RowLaw c x",*(f"  | ⟨{c},_⟩ => rows{c}" for c in range(6)),
        "#print axioms rawRows","end Census.LocalLinkTables",""]
    (out/(m+".lean")).write_text("\n".join(lines));order.append(m)
    (out/"local-rows.modules").write_text("\n".join(order)+"\n")

def main():
    import argparse
    import os
    import shutil
    from coverage_columns_release import compile_modules
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("output",type=Path)
    ap.add_argument("--run",action="store_true")
    ap.add_argument("--resume",action="store_true")
    ap.add_argument("--lean",default="lean")
    ap.add_argument("--prebuilt",type=Path,action="append",default=[])
    args=ap.parse_args()
    out=args.output.resolve()
    if out==HERE: ap.error("choose a dedicated output directory")
    out.mkdir(parents=True,exist_ok=True)
    geos=[Geometry(x) for x in CAPSETS]
    (out/"LocalLinkData.lean").write_text(graph_data(geos))
    (out/"LocalLinkRowData.lean").write_text(row_data(geos))
    row_proofs(out)
    if args.run:
        paths=[*args.prebuilt,*(HERE/d for d in [".one-release",".one-work",".physical-align",".fan-local"])]
        os.environ["LEAN_PATH"]=os.pathsep.join([*(str(d.resolve()) for d in (HERE/".lake/packages").glob("*/.lake/build/lib/lean")),os.getenv("LEAN_PATH","")])
        binary=Path(shutil.which(args.lean) or args.lean).resolve()
        names=(out/"local-rows.modules").read_text().splitlines()+["LocalLinkGraph","LocalLinkPhysical"]
        compile_modules(out,names,binary,paths,3500000,3500000,args.resume)

if __name__=="__main__":
    main()
