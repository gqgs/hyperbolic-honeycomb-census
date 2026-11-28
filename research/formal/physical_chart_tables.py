"""Reproduce the six directed edge-fan chart dictionaries from the original geometric rows."""
import argparse
from collections import deque
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from audit_geometry import CAPSETS, Geometry


def source_data(geometry):
    moves = (geometry.s2, geometry.s3)
    roots = [min(geometry.at[a]) for a in range(30)]
    words = [None] * 336
    for vertex, root in enumerate(roots):
        words[root] = ()
        queue = deque([root])
        while queue:
            x = queue.popleft()
            for r, step in enumerate(moves):
                j = step[x]
                assert geometry.flags[j][0] == vertex
                if words[j] is None:
                    words[j] = (*words[x], r)
                    queue.append(j)
    assert all(w is not None and all(a != b for a, b in zip(w, w[1:])) for w in words)
    signatures = []
    for base in range(336):
        x = base
        value = 0
        for n in range(19):
            value += (geometry.tags[x] + 8 * (x == base)) << (4*n)
            x = moves[n % 2][x]
        signatures.append(value)
    distinct = sorted(set(signatures))
    labels = [distinct.index(v) for v in signatures]
    allowed = [set() for _ in range(336)]
    for chart in geometry.charts:
        domain = dict(chart)
        x = min(domain)
        a = geometry.flags[x][0]
        assert x == roots[a] and len(domain) == len(set(domain.values())) and set(domain) == set(geometry.at[a])
        image = domain[x]
        assert a not in allowed[image]
        allowed[image].add(a)
        for f, target in domain.items():
            v = image
            for r in words[f]:
                v = moves[r][v]
            assert v == target
    masks = [None] * len(distinct)
    for x, ids in enumerate(allowed):
        assert ids == {a for a, root in enumerate(roots) if signatures[root] == signatures[x]}
        value = sum(1 << a for a in ids)
        old = masks[labels[x]]
        assert old is None or old == value
        masks[labels[x]] = value
    return roots, [2*len(w) + (w[0] if w else 0) for w in words], labels, distinct, masks, len(geometry.charts)


def packed(values):
    return hex(sum(v << (9*i) for i, v in enumerate(values)))


def array(values):
    return "#[" + ",".join(map(str, values)) + "]"


def generate():
    all_cases = [source_data(Geometry(caps)) for caps in CAPSETS]
    ns = "Census.Geometry.Recovery.PhysicalChart.Raw"
    rows = ["import LocalLinkData", "namespace " + ns, "open Census.LocalLinkTables"]
    for c,(roots, paths, classes, values, masks, _) in enumerate(all_cases):
        rows.append(f"private def packed{c} : Array Nat := {array(map(packed,(roots,paths,classes)))}")
        rows.append(f"private def signatures{c} : Array Nat := {array(map(hex,values))}")
        rows.append(f"private def geometricMasks{c} : Array Nat := {array(map(hex,masks))}")
    for name in ("packed","signatures","geometricMasks"):
        rows.extend([f"private def {name} : Case → Array Nat",
                     *(f"  | ⟨{c},_⟩ => {name}{c}" for c in range(6))])
    rows.extend(["def axis (c : Case) (x : Flag) : Fin 30 := Fin.ofNat 30 (corners c x 0)",
         "def root (c : Case) (a : Fin 30) : Flag := Fin.ofNat 336 (slot ((packed c)[0]!) a.val)",
         "def pathCode (c : Case) (x : Flag) := slot ((packed c)[1]!) x.val",
         "def profileId (c : Case) (x : Flag) := slot ((packed c)[2]!) x.val",
         "def profileCount (c : Case) := (signatures c).size",
         "def profileWord (c : Case) (j : Nat) := (signatures c).getD j 0",
         "def mask (c : Case) (j : Nat) := (geometricMasks c).getD j 0",
         "def allowed (c : Case) (a : Fin 30) (image : Flag) := (mask c (profileId c image)).testBit a.val",
         "end " + ns,""])
    result = {"GeometricPhysicalChartData": "\n".join(rows)}
    for c,(_,_,_,ds,_,_) in enumerate(all_cases):
        mods = []
        for k in range(7):
            name=f"GeometricPhysicalChartCase{c}B{k}"
            mods.append(name)
            xs = ["import GeometricPhysicalChartChecks", "namespace "+ns, "open Census.LocalLinkTables",
                  "set_option maxRecDepth 100000", "set_option maxHeartbeats 0"]
            for j in range(k*48,(k+1)*48,6):
                xs.append(f"theorem ok{c}_{j} : block (test {c}) {j} 6=true := by decide +kernel")
            xs+=["end "+ns,""]
            result[name]="\n".join(xs)
        xs=[*("import "+m for m in mods),"namespace "+ns,"open Census.LocalLinkTables",
            "set_option maxRecDepth 100000","set_option maxHeartbeats 0"]
        group=[(j,6,f"ok{c}_{j}") for j in range(0,336,6)]
        while len(group)>1:
            merged=[]
            for i in range(0,len(group),2):
                j,n,v=group[i]
                if i+1==len(group): merged.append(group[i]);continue
                _,m,w=group[i+1];name=f"merge{c}_{j}_{n+m}"
                xs.append(f"private theorem {name} : block (test {c}) {j} {n+m}=true := @block_join (test {c}) _ _ _ {v} {w}")
                merged.append((j,n+m,name))
            group=merged
        xs.extend([f"theorem row{c} (x : Flag) : RowLaw {c} x :=",
               f"  of_decide_eq_true (by simpa [test] using block_at {group[0][2]} x.val (by omega) (by omega))",
               f"theorem mask{c} : MaskLaw {c} := by decide +kernel",
               "end "+ns,""])
        result[f"GeometricPhysicalChartCase{c}"]="\n".join(xs)
    xs=[*(f"import GeometricPhysicalChartCase{c}" for c in range(6)), "namespace "+ns,"open Census.LocalLinkTables",
        "theorem rows : (c : Case) → ∀ x, RowLaw c x",*(f"  | ⟨{c},_⟩ => row{c}" for c in range(6)),
        "theorem masks : (c : Case) → MaskLaw c",*(f"  | ⟨{c},_⟩ => mask{c}" for c in range(6)),
        "#print axioms rows","#print axioms masks","end "+ns,""]
    result["GeometricPhysicalChartCases"]="\n".join(xs)
    return result, [x[-1] for x in all_cases]


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("directory",type=Path)
    cli.add_argument("--check",action="store_true",help="compare every generated source to the saved source")
    args=cli.parse_args();args.directory.mkdir(parents=True,exist_ok=True)
    sources,counts=generate()
    for name,source in sources.items():
        p=args.directory/(name+".lean")
        if args.check:
            if p.read_text()!=source:raise ValueError(f"source mismatch in {p}")
        else:p.write_text(source)
    print(f"Compared every ordered chart pair to the original metric construction; {counts} charts, {len(sources)} Lean files")

if __name__=="__main__":main()
