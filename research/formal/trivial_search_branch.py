"""Certify the original selector meaning of the inputs used in conditional RUP proofs.

All option IDs below are zero-based. The compact CNF and its hints are untrusted.
Each generated kernel computation checks a specific literal row of the RUP theorem.
"""
from argparse import ArgumentParser
from pathlib import Path

from trivial_search_compact import HERE, Verifier, read_facts, read_rows


def generate(directory, slice_dir, single=False):
    name = "p2_5"
    options = (313,) if single else (313, 260)
    branch = "P25Option314" if single else "P25Branch"
    output = "trivial_search_option314" if single else "trivial_search_branch_p25"
    rup = "BitRup" + branch
    ns = "Census.TrivialCompact." + branch
    ids = [int(x) for x in (slice_dir / (rup + ".inputs")).read_text().splitlines()]
    units = len(options)
    base_count = len(ids) - units
    if ids[-units:] != [-i-1 for i in range(units)] or any(i <= 0 for i in ids[:base_count]):
        raise ValueError("unexpected initial row or unit numbering")
    raw = list(read_rows(directory / (name + ".compact.cnf")))
    facts = list(read_facts(directory / (name + ".compact.facts")))
    v = Verifier(name, directory)
    hints = []
    blocker_ids = set()
    for j in ids[:base_count]:
        clause, fact = raw[j-1], facts[j-1]
        v.verify(clause, fact)
        tag, k = fact
        if tag == "block":
            blocker_ids.add(k)
        hints.append({"row": 4*k, "clash": 1, "path": 4*k+2, "block": 3}[tag])
    if len(blocker_ids) != 1:
        raise ValueError("expected exactly one candidate blocker")
    record, = blocker_ids
    candidate = v.bans[record]
    seed = sum(1 << i for i in options)
    if [j for j,m in enumerate(v.bans) if m & seed == seed] != [record]:
        raise ValueError("unexpected conditional archive")
    return render(single, candidate, hints)


def render(single, candidate, hints):
    """Emit semantic theorems from a candidate and untrusted hints in RUP leaf order."""
    options = (313,) if single else (313, 260)
    branch = "P25Option314" if single else "P25Branch"
    output = "trivial_search_option314" if single else "trivial_search_branch_p25"
    rup = "BitRup" + branch
    ns = "Census.TrivialCompact." + branch
    units = len(options)
    base_count = len(hints)
    seed = sum(1 << i for i in options)
    chunks = [hints[i:i+16] for i in range(0, len(hints), 16)]
    settings = ["set_option Elab.async false", "set_option maxRecDepth 100000",
                "set_option maxHeartbeats 0"]
    end = ["end " + ns, ""]
    # The one-option proof uses the same accepted endpoint and reuses its expensive
    # acceptance check. The concrete blocks of literal rows are checked afresh:
    # this preserves independence of the two different solver slices.
    ds = ["import trivial_search_cover", "import trivial_search_p2_5", "import TrivialMaskTables",
          "import " + rup + "Data"]
    if single:
        ds.append("import trivial_search_branch_p25_data")
    ds += ["", "namespace " + ns, "open TrivialMask TrivialChain.p2_5 BitRup." + rup] + settings
    accept = "Census.TrivialCompact.P25Branch.accepted" if single else "by decide +kernel"
    full = "Census.TrivialCompact.P25Branch.fullRow" if single else "by decide +kernel"
    ds += [f"def candidate : Nat := {candidate}", f"def seedMask : Nat := {seed}",
           "def hints : Array (Array Nat) := #[\n  " + ",\n  ".join(
              "#[" + ",".join(map(str,row)) + "]" for row in chunks) + "]",
           "def hint (j : Nat) : Hint := let k := hints[j/16]![j%16]!; match k%4 with",
           "  | 0 => .row (k/4) | 1 => .clash | 2 => .polygon (k/4) | _ => .blocker 0",
           "def baseCheck (j : Nat) := check problem index (fun _ => candidate) 1 (row j) (hint j)",
           f"theorem fullRow : rowOK problem candidate=true := {full}",
           f"theorem accepted : leaf problem candidate=1 := {accept}",
           "theorem includesSeed : below seedMask candidate=true := by decide +kernel"]
    ds.extend(f"theorem seed{i} : seedMask.testBit {i}=true := by decide +kernel" for i in options)
    files = {output + "_data.lean": "\n".join(ds + end)}

    def join(todo, lines):
        while len(todo) > 1:
            nxt = []
            for j in range(0, len(todo), 2):
                if j+1 == len(todo):
                    nxt.append(todo[j])
                    continue
                lo, a, left = todo[j]
                lo2, b, right = todo[j+1]
                assert lo+a == lo2
                lab = f"check_{lo}_{a+b}"
                lines += [f"theorem {lab} : segment baseCheck {lo} {a+b}=true :=",
                          f"  @segment_join baseCheck {lo} {a} {b} {left} {right}"]
                nxt.append((lo, a+b, lab))
            todo = nxt
        return todo[0]

    roots, parts = [], []
    # Five checks per reduction bounds peak memory on every independent shard.
    chunk = 90
    for first in range(0, base_count, chunk):
        lines = ["import " + output + "_data", "namespace " + ns] + settings
        todo = []
        for lo in range(first, min(first+chunk, base_count), 5):
            width = min(5, base_count-lo)
            lab = f"check_{lo}_{width}"
            lines.append(f"private theorem {lab} : segment baseCheck {lo} {width}=true := by decide +kernel")
            todo.append((lo, width, lab))
        roots.append(join(todo, lines))
        target = output + f"_part{first//chunk:02d}"
        parts.append(target)
        files[target + ".lean"] = "\n".join(lines + end)
    last = ["import " + part for part in parts]
    last += ["import " + rup, "namespace " + ns,
             "open TrivialMask TrivialChain.p2_5 BitRup." + rup + " BitRup.Sparse"] + settings + [""]
    _, _, root = join(roots, last)
    letters = ["a", "b"][:units]
    params = " ".join(f"({l} : {i}∈ids)" for i,l in zip(options,letters))
    last += [f"theorem unique (ids : List Nat) (sol : ids∈fullSolutions problem) {params} :",
             "    mask ids=candidate := by",
             "  classical", "  by_cases same : mask ids=candidate", "  · exact same",
             "  exfalso", "  apply contradiction (mask ids).testBit", "  intro j hj",
             f"  by_cases old : j<{base_count}", "  · have verified : baseCheck j=true := by",
             f"      simpa using List.all_eq_true.mp {root} j (List.mem_range.mpr old)",
             "    exact clause_sound problem cleanOptions good_p2_5 index indexed _ 1 ids sol",
             "      (singleOutside good_p2_5 sol fullRow same) (row j) (hint j) verified"]
    if single:
        last += [f"  · have unit : j={base_count} := by omega", "    subst j; exact unitPositive a"]
    else:
        last += [f"  · by_cases first : j={base_count}", "    · subst j; exact unitPositive a",
                 f"    · have second : j={base_count+1} := by omega", "      subst j; exact unitPositive b"]
    last += ["", "theorem count_prefix : count problem seedMask = 1 := by",
             "  apply count_unique good_p2_5 includesSeed fullRow accepted", "  intro ids hs"]
    arguments = [f"(by simpa using (below_iff _ _).mp hs.2 {i} seed{i})" for i in options]
    last += ["  exact unique ids hs.1 " + arguments[0]] + ["    " + arg for arg in arguments[1:]]
    last += ["#print axioms unique", "#print axioms count_prefix"]
    files[output + ".lean"] = "\n".join(last + end)
    return files


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--base", type=Path, default=HERE/".trivial-search")
    p.add_argument("--slice-dir", type=Path)
    p.add_argument("--single", action="store_true")
    p.add_argument("--check", action="store_true")
    a = p.parse_args()
    directory = a.slice_dir or HERE / ".bit-rup-work" / ("option314" if a.single else "branch-pair")
    out = generate(a.base, directory, a.single)
    for name, contents in out.items():
        path = HERE / name
        if a.check:
            if path.read_text() != contents:
                raise ValueError("stale " + name)
        else:
            path.write_text(contents)
    print("Matched" if a.check else "Created", len(out), "conditional kernel proof modules", flush=True)
