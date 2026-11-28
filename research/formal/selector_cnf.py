"""Match audit_sat's signed DIMACS clauses with independently checked semantic rules.

Without arguments this regenerates the archived 50-clause fixture bridge.
Pass --dimacs and --masks for a byte-order comparison against a larger table.
No solver, proof trace, or external SAT library is used by this generator.
"""

import argparse
import ast
import json
import re
from collections import defaultdict
from pathlib import Path

from generate import CAPSETS, Geometry, Problem, subgroups

HERE = Path(__file__).resolve().parent


def tagged(p, bans, accept):
    """Emit (one-based DIMACS clause, rule); return table var index -> meaning."""
    names = [None] + [("base", ("option", i)) for i in range(len(p.options))]

    def fresh(meaning):
        names.append(meaning)
        return len(names) - 1

    def amo(g, row):
        ordered = sorted(set(row))
        old = []
        prev = None
        for j, v in enumerate(ordered):
            b = names[v][1]
            if g[0] == "row":
                i = b[1]
            elif g[0] == "second":
                assert b[:2] == g
                i = b[2]
            else:
                assert b[0] == "half" and g[1] in b[1:]
                i = b[2] if b[1] == g[1] else b[1]
            prior = tuple(old)
            if prev is not None:
                accept([-prev, -v], ("clash", g, prior, i))
            if j + 1 < len(ordered):
                nxt = fresh(("initial", tuple(names[t][1] for t in ordered[:j+1])))
                accept([-v, nxt], ("insert", g, prior, i))
                if prev is not None:
                    accept([-prev, nxt], ("carry", g, prior, i))
                prev = nxt
            old.append(i)

    byrow = {tuple(row): x for x, row in enumerate(p.rows)}
    for row in set(map(tuple, p.rows)):
        x = byrow[row]
        accept(row, ("row", x))
        amo(("row", x), row)

    domains = [set()] + [{x for x, _ in opt} for opt in p.options]
    second, halves, halfrows = defaultdict(dict), {}, defaultdict(set)

    def half(x, y):
        key = tuple(sorted((x, y)))
        if key not in halves:
            halves[key] = fresh(("base", ("half", *key)))
        v = halves[key]
        halfrows[x].add(v)
        halfrows[y].add(v)
        return v

    for x, row in enumerate(p.step):
        for y, a in row.items():
            for z, b in p.step[y].items():
                if a != b and not domains[a].isdisjoint(domains[b]):
                    continue
                args = (x, y, z, a-1, b-1)
                if p.p[x] == 3:
                    c = p.step[z].get(x)
                    if c not in (a,b):
                        accept([-a,-b] if c is None else [-a,-b,c], ("triangle",*args))
                elif p.p[x] == 4:
                    accept([-a,-b,half(x,z)], ("square",*args))
                else:
                    assert p.p[x] == 6
                    if z not in second[x]:
                        second[x][z] = fresh(("base", ("second", x, z)))
                    accept([-a,-b,second[x][z]], ("hexStart",*args))
    for x, dests in second.items():
        amo(("second",x), dests.values())
        for y, u in dests.items():
            for z, a in p.step[y].items():
                accept([-u,-a,half(x,z)], ("hexEnd", x,y,z,a-1))
    for x, row in halfrows.items():
        amo(("half",x), row)
    for xs in bans:
        accept([-(i+1) for i in xs], ("block", tuple(xs)))
    return names


def lean_nat(xs):
    return "[" + ",".join(map(str,xs)) + "]"


def base(b):
    return "(." + " ".join(map(str,b)) + ")"


def var(v):
    if v[0] == "base":
        return ".base " + base(v[1])
    return ".initial [" + ",".join(base(b) for b in v[1]) + "]"


def rule(r):
    if r[0] in ("carry","insert","clash"):
        return f".{r[0]} {base(r[1])} {lean_nat(r[2])} {r[3]}"
    if r[0] == "block":
        return ".block " + lean_nat(r[1])
    return "." + " ".join(map(str,r))


def naming_lean(names, used):
    """Only variables referenced by the actual core need a specified name."""
    rows = ["def names : Array (Array Var) := #["]
    for lo in range(0, max(used)+1, 32):
        chunk = [var(names[i+1]) if i in used else ".base (.option 0)"
                 for i in range(lo, min(lo+32,max(used)+1))]
        rows.append("  #[" + ",".join(chunk) + "],")
    rows[-1] = rows[-1][:-1] + "]"
    return "\n".join(rows) + "\ndef naming (i : Nat) : Var := (names[i/32]!)[i%32]!"


def fixture():
    p = Problem(Geometry(CAPSETS[0]), subgroups(Geometry(CAPSETS[0]).group)[0])
    f = json.loads((HERE.parent/"census_audit_fixture.json").read_text())
    bans = [sorted({p.step[x][p.s1[t]]-1 for x,t in enumerate(end)}) for end in f["endpoints"]]
    source = (HERE/"Fixture.lean").read_text()
    original = [c for block in re.findall(r"^def block\d+ : CNF Nat := \((\[.*?\]) : List",source,re.M)
                for c in ast.literal_eval(block)]
    indices = ast.literal_eval(re.search(r"^def indices : List Nat := (.*)",source,re.M).group(1))
    marked = []
    def receive(c,r):
        packed = [2*(abs(i)-1)+(i>0) for i in c]
        assert original[len(marked)] == packed
        marked.append(r)
    names = tagged(p,bans,receive)
    assert len(original) == len(marked)
    used = {u//2 for i in indices for u in original[i]}
    return "\n".join(["import SelectorCNFChecker", "import Fixture", "import Tables",
        "", "-- Generated from the exact archived core and the independent endpoint fixture.",
        "namespace Census.SelectorCNF.FixtureBridge", "open Std.Sat", "set_option maxRecDepth 200000",
        "set_option maxHeartbeats 0", naming_lean(names,used),
        "def bans : List (List Nat) := ["+",".join(lean_nat(b) for b in bans)+"]",
        "def rules : List Rule := [\n  "+",\n  ".join(rule(marked[i]) for i in indices)+"]",
        "theorem core_checked : Certified p0_0 bans naming Census.Fixture.core := by",
        "  apply certified_of_zip (rules:=rules) <;> decide +kernel",
        "theorem fixture_clean : PositiveSearch.clean p0_0 = true := by decide +kernel",
        "theorem fixture_coherent : coherent p0_0 = true := by decide +kernel",
        "theorem fixture_exhaustive {ids : List Nat} (hv : valid p0_0 ids = true) :",
        "    ∃ b ∈ bans, ∀ i ∈ b, i ∈ ids :=",
        "  blocked_complete fixture_clean fixture_coherent core_checked Census.Fixture.core_unsat hv",
        "theorem bans_valid : bans.all (valid p0_0) = true := by decide +kernel",
        "/-- Both rows are valid, and every valid selector has the same complete",
        "endpoint map on all 56 flags as one of these two independently recorded rows. -/",
        "theorem fixture_endpoints {ids : List Nat} {e : Nat} (he : assembled p0_0 ids = some e)",
        "    (hv : validEnd p0_0 e = true) : ∃ b ∈ bans, ∃ v, assembled p0_0 b = some v ∧",
        "      validEnd p0_0 v = true ∧ ∀ x < p0_0.n, slot e x = slot v x := by",
        "  let m : Model p0_0 ids e := ⟨fixture_clean,fixture_coherent,he,hv⟩",
        "  obtain ⟨b,hb,sub⟩ := fixture_exhaustive (ids:=ids) (by simpa [valid,he] using hv)",
        "  obtain ⟨v,t⟩ := model_of_valid fixture_clean fixture_coherent (List.all_eq_true.mp bans_valid b hb)",
        "  exact ⟨b,hb,v,t.assembly,t.closes,equal_lanes_of_block m t sub⟩",
        "#print axioms fixture_exhaustive", "#print axioms fixture_endpoints",
        "end Census.SelectorCNF.FixtureBridge", ""])


def pilot():
    source = (HERE/"BitRupP25Pilot.lean").read_text()
    def arr(name):
        s=re.search(r"def "+name+r" : Array Nat := #\[(.*?)\]",source,re.S).group(1)
        return ast.literal_eval("["+s+"]")
    ids, variables, masks = arr("ids"), arr("variables"), arr("masks")
    leaves = ids[:-1]
    dense = {v:i for i,v in enumerate(variables)}
    g=Geometry(CAPSETS[2])
    prob=Problem(g,subgroups(g.group)[5])
    subset=set(leaves)
    rows=[]
    count=0
    def accept(c,r):
        nonlocal count
        count+=1
        if count not in subset:
            return
        local=[2*dense[abs(lit)-1]+(lit>0) for lit in c]
        mask=0
        for k in local: mask |= 1<<k
        assert masks[len(rows)]==mask and leaves[len(rows)]==count
        rows.append((count,local,r))
    names=tagged(prob,[],accept)
    assert len(rows)==len(leaves)==31
    return "\n".join(["import SelectorCNFRules","import Tables","import BitRupP25Pilot",
        "", "-- Generated by selector_cnf.py --pilot. The RUP variable map and masks",
        "-- are the exact constants imported from the independently checked trace.",
        "namespace Census.SelectorCNF.P25Pilot", "open Std.Sat", "set_option maxHeartbeats 0",
        "set_option maxRecDepth 100000", naming_lean(names,set(variables)),
        "def localName (n : Nat) : Var := naming (BitRup.P25Pilot.variables[n]?.getD 0)",
        "def raw (xs : List Nat) : CNF.Clause Nat := xs.map fun k => (k/2, k%2 == 1)",
        "def dataRows : Array (Nat × List Nat × Rule) := #[\n  "+
        ",\n  ".join(f"({i},{lean_nat(c)},{rule(r)})" for i,c,r in rows)+"]",
        "def data (i : Fin 31) := dataRows[i.val]!",
        "def ok (i : Fin 31) := let (j,vs,r) := data i",
        "  decide (BitRup.P25Pilot.ids[i.val]! = j ∧ r.OK p2_5 [] ∧",
        "    decodeClause localName (raw vs) = r.literals p2_5 ∧ BitRup.encode (raw vs) = BitRup.P25Pilot.row i)",
        "private theorem verified (i : Fin 31) : ok i = true := by decide +revert +kernel",
        "theorem model_consequence {ids : List Nat} {e : Nat} (m : Model p2_5 ids e) :",
        "      BitRup.Sat (BitRup.P25Pilot.relabel (fun v => (naming v).value ids p2_5 e))",
        "        (BitRup.P25Pilot.row 31) := by",
        "  apply BitRup.P25Pilot.consequence",
        "  intro i hi", "  let t : Fin 31 := ⟨i,hi⟩",
        "  obtain ⟨_,ruleOK,eq,mask⟩ := of_decide_eq_true (verified t)",
        "  have sat := clause_sound m (bans:=[]) (by simp [Avoids]) _ ruleOK localName _ eq",
        "  change BitRup.Sat _ (BitRup.P25Pilot.row t)",
        "  rw [← mask]", "  exact (BitRup.sat_encode _ _).mpr sat",
        "#print axioms model_consequence","end Census.SelectorCNF.P25Pilot",""])


def file_check(case, subgroup, dimacs, mask_file):
    g = Geometry(CAPSETS[case])
    p = Problem(g,subgroups(g.group)[subgroup])
    def masks():
        for line in mask_file.read_text().splitlines():
            mask = int(line)
            assert 0 <= mask < (1 << len(p.options))
            yield [i for i in range(mask.bit_length()) if (mask >> i) & 1]
    with dimacs.open() as src:
        header = src.readline().split()
        assert header[:2] == ["p","cnf"]
        nvar, nclauses = map(int,header[2:])
        count = 0
        def receive(c, r):
            nonlocal count
            count += 1
            actual = list(map(int,src.readline().split()))
            if actual != [*c,0]:
                raise ValueError(f"Clause {count} differs")
        names = tagged(p,masks(),receive)
        assert (len(names)-1,count) == (nvar,nclauses) and not src.read().strip()
        print(f"Matched all {count} signed clauses and {nvar} ordered variable names")


if __name__ == "__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--check",action="store_true")
    ap.add_argument("--pilot",action="store_true")
    ap.add_argument("--dimacs",type=Path)
    ap.add_argument("--masks",type=Path)
    ap.add_argument("--case",type=int,default=2)
    ap.add_argument("--subgroup",type=int,default=5)
    args=ap.parse_args()
    if args.dimacs is not None:
        if args.masks is None: ap.error("--dimacs requires --masks")
        file_check(args.case,args.subgroup,args.dimacs,args.masks)
    else:
        dst=HERE/("SelectorCNFP25Pilot.lean" if args.pilot else "SelectorCNFFixture.lean")
        text=pilot() if args.pilot else fixture()
        if args.check:
            if dst.read_text()!=text: raise SystemExit(f"{dst.name} differs")
            print("Matched",dst.name)
        else: dst.write_text(text)
