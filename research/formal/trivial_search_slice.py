"""Recreate a semantic certificate for the compact p2_5 LRAT slice."""
from argparse import ArgumentParser
from pathlib import Path

from trivial_search_compact import HERE, Verifier, read_rows, read_facts


def build(directory):
    name="p2_5"
    rows=list(read_rows(directory/(name+".compact.cnf")))
    facts=list(read_facts(directory/(name+".compact.facts")))
    ids=[int(x) for x in (directory/(name+".compact.ids")).read_text().splitlines()]
    if len(ids)!=55 or len(set(ids))!=55:
        raise ValueError("unexpected p2_5 proof slice")
    audit=Verifier(name,directory)
    subset=[]
    banids=[]
    for id1 in ids:
        r,f=rows[id1-1],facts[id1-1]
        audit.verify(r,f)
        tag,k=f
        if tag=="block" and k not in banids: banids.append(k)
        subset.append((tag,k))
    tags={"row":".row","clash":".clash","path":".polygon","block":".blocker"}
    hints=[tags[t] if t=="clash" else f"({tags[t]} {banids.index(k) if t=='block' else k})" for t,k in subset]
    out=["import trivial_search_compact","import trivial_search_p2_5","import TrivialMaskTables",
         "import BitRupP25Compact","", "namespace Census.TrivialCompact.P25Slice",
         "open TrivialMask TrivialChain.p2_5 BitRup.P25Compact BitRup.Sparse",
         "set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 0",
         "def hints : Array Hint := #["+ ",".join(hints)+"]",
         "def blockerIds : Array Nat := #["+ ",".join(map(str,banids))+"]",
         "def blockers : Array Nat := #["+ ",".join(str(audit.bans[k]) for k in banids)+"]",
         "def ban (b : Nat) := blockers[b]!", ""]
    for lo in range(0,55,5):
        out += [f"private theorem check{lo} : (List.range 5).all (fun d =>",
                f"    check problem index ban {len(banids)} (row ({lo}+d)) hints[{lo}+d]!) = true := by decide +kernel"]
    out += ["theorem checked (j : Nat) (hj : j<55) :",
            f"    check problem index ban {len(banids)} (row j) hints[j]! = true := by"]
    for lo in range(0,55,5):
        if lo<50: out+= [f"  by_cases h{lo} : j<{lo+5}"]
        indent="  · " if lo<50 else "  "
        out.extend([indent+f"have h := List.all_eq_true.mp check{lo} (j-{lo}) (List.mem_range.mpr (by omega))",
                    ("    " if lo<50 else "  ")+f"simpa only [show {lo}+(j-{lo})=j by omega] using h"])
    for j in range(len(banids)):
        out += [f"theorem rowHit{j} : rowOK problem (ban {j})=true := by decide +kernel",
                f"theorem accepted{j} : leaf problem (ban {j})=1 := by decide +kernel"]
    out += ["",f"theorem hits (b : Nat) (hb : b<{len(banids)}) : rowOK problem (ban b)=true := by"]
    for j in range(len(banids)-1):
        out += [f"  by_cases b{j} : b={j}",f"  · simpa only [b{j}] using rowHit{j}"]
    out+= [f"  have eq : b={len(banids)-1} := by omega",f"  simpa only [eq] using rowHit{len(banids)-1}",
           "","theorem outside (ids : List Nat) (sol : ids∈fullSolutions problem)",
           f"    (different : ∀ b<{len(banids)}, mask ids≠ban b) : Outside ban {len(banids)} ids := by",
           "  intro b hb sub","  apply different b hb","  apply exact_of_meets good_p2_5 _ sol sub",
           "  intro r hr","  have h := beq_iff_eq.mp (List.all_eq_true.mp (hits b hb) r hr)",
           "  obtain ⟨a,one⟩ := List.length_eq_one_iff.mp",
           "    (show (r.filter (ban b).testBit).length=1 by simpa [List.countP_eq_length_filter] using h)",
           "  exact ⟨a,List.mem_filter.mp (one ▸ (by simp : a ∈ [a]))⟩","",
           "theorem antecedents (ids : List Nat) (sol : ids∈fullSolutions problem)",
           f"    (different : ∀ b<{len(banids)}, mask ids≠ban b) (j : Nat) (hj : j<55) :",
           "    Satisfies (mask ids).testBit (row j) :=",
           f"  clause_sound problem cleanOptions good_p2_5 index indexed ban {len(banids)} ids sol",
           "    (outside ids sol different) (row j) hints[j]! (checked j hj)","",
           "theorem reached133164 (ids : List Nat) (sol : ids∈fullSolutions problem)",
           f"    (different : ∀ b<{len(banids)}, mask ids≠ban b) : Satisfies (mask ids).testBit (row 58) :=",
           "  consequence _ (antecedents ids sol different)","",
           "#print axioms reached133164","end Census.TrivialCompact.P25Slice",""]
    return "\n".join(out)


if __name__=="__main__":
    p=ArgumentParser(description=__doc__)
    p.add_argument("--base",type=Path,default=HERE/".trivial-search")
    p.add_argument("--check",action="store_true")
    args=p.parse_args()
    src=build(args.base)
    file=HERE/"trivial_search_slice_p25.lean"
    if args.check:
        if file.read_text()!=src: raise ValueError("wrong concrete compact slice")
    else: file.write_text(src)
    print(file.name,len(src),flush=True)
