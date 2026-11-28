"""Generate a six-to-one projection of two actual one-cap markings.

The 21 source options were discovered as row 868 of the sorted raw masks.
Reproduction uses just these option IDs, the original p0_5 and p0_0 tables,
and the first full-stabilizer one-cap marking. Each claim is checked in Lean.
"""
from argparse import ArgumentParser
from pathlib import Path
from three_cap_positive import table_data, lane

HERE = Path(__file__).resolve().parent
BIG = [4,18,49,83,95,129,137,173,207,281,297,342,347,373,377,389,399,413,448,493,511]
SMALL = [0,1,4,6,10,11,14,15]

def marking(problem, choices):
    n, s1, s2, s3, tags, _, rows, options = table_data(problem)
    ids = []
    for row in rows:
        if any(i in ids for i in row):
            continue
        hit, = set(row).intersection(choices)
        ids.insert(0, hit)
    if sorted(ids) != choices:
        raise ValueError("incomplete marked selector")
    e = sum(options[i][1] for i in choices)
    return n, (e,s1,s2,s3), tags, ids

def source():
    n, g, tag, src = marking("p0_5", BIG)
    m, h, typ, dst = marking("p0_0", SMALL)
    f = [-1]*n
    f[0] = 0
    queue = [0]
    for x in queue:
        y = f[x]
        assert lane(tag,x) == lane(typ,y)
        for wr,ws in zip(g,h):
            a,b = lane(wr,x),lane(ws,y)
            if f[a] == -1:
                f[a] = b
                queue.append(a)
            else:
                assert f[a] == b
    if len(queue) != n or any(f.count(y)!=6 for y in range(m)):
        raise ValueError("incorrect covering degree")
    word = sum(y<<(9*x) for x,y in enumerate(f))
    lines = ["import EndpointLanguageFold","", "namespace Census.EndpointLanguage.OneCapCover",
        "open EndpointRegister RegisterGauge UniversalSite TrivialMask", "set_option maxHeartbeats 0",
        "set_option maxRecDepth 100000", "set_option Elab.async false", ""]
    for prefix,table,ids,words in (("large","p0_5",src,g),("small","p0_0",dst,h)):
        idsText=str(ids).replace(" ","")
        mask=sum(1<<i for i in ids)
        lines += [f"def {prefix}Ids : List Nat := {idsText}",
            f"def {prefix}Word : Nat := {words[0]}",
            f"theorem {prefix}Table : {table}∈suppliedTables := List.mem_of_getElem? (i := {5 if table=='p0_5' else 0}) (rfl : suppliedTables[{5 if table=='p0_5' else 0}]? = some {table})",
            f"theorem {prefix}Assembly : assembled {table} {prefix}Ids=some {prefix}Word := by decide +kernel",
            f"theorem {prefix}Member : {prefix}Ids∈fullSolutions {table} := List.mem_filter.mpr",
            f"  ⟨trace_selects {mask} _ _ (by decide +kernel),by decide +kernel⟩",
            f"def {prefix} : Accepted {table} {prefix}Word := of_table {prefix}Table (by decide +kernel)",""]
    lines += [f"def code : Nat := {word}",
        "local instance : NeZero p0_0.n := ⟨by decide⟩","local instance : NeZero p0_5.n := ⟨by decide⟩",
        "def projection (i : Fin p0_5.n) : Fin p0_0.n := Fin.ofNat _ (slot code i.val)",
        "private theorem tags : ∀ i, stateType i=stateType (projection i) := by decide +kernel",
        "private theorem ranks : ∀ i r, projection (large.rank r i)=small.rank r (projection i) := by decide +kernel",
        "theorem degree : ∀ j : Fin p0_0.n, ((List.ofFn projection).count j)=6 := by decide +kernel",
        "theorem same (i : Fin p0_5.n) : Same large small i (projection i) := same_of_projection _ _ projection tags ranks i",
        "theorem same_tiling : family largeTable large 0 = family smallTable small 0 ∧",
        "    flags largeTable large 0 = flags smallTable small 0 :=",
        "  realizes_same largeTable large smallTable small (same 0)",
        "#print axioms largeMember","#print axioms smallMember","#print axioms degree","#print axioms same_tiling",
        "end Census.EndpointLanguage.OneCapCover",""]
    return "\n".join(lines)

if __name__=="__main__":
    ap=ArgumentParser(description=__doc__)
    ap.add_argument("--check",action="store_true")
    ar=ap.parse_args()
    path=HERE/"EndpointLanguageOneCap.lean"
    text=source()
    if ar.check:
        if path.read_text()!=text: raise ValueError("changed selector projection")
    else:
        path.write_text(text)
