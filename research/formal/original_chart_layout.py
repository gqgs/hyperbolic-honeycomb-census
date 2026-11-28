"""Generate kernel checks for the original selector layouts and inverse lane dictionaries."""
import argparse
from pathlib import Path

from three_cap_positive import lane, table_data
from trivial_search_indices import chunks

TABLES = [f"p{c}_{j}" for c, count in enumerate([6, 5, 6, 16, 1, 1]) for j in range(count)]
EXISTING = {"p0_5", "p1_4", "p2_5"}
BASE = "Census.Geometry.Recovery.SelectorRecovery"
SETTINGS = ["set_option maxHeartbeats 0", "set_option maxRecDepth 100000", "set_option Elab.async false"]


def write(out, name, imports, body, ns):
    content = [*(f"import {m}" for m in imports), "", *SETTINGS,
               "namespace " + ns, "open Census EndpointPartition TrivialMask TrivialChain",
               *body, "end " + ns, ""]
    (out / (name + ".lean")).write_text("\n".join(content))


def merge(names, theorem):
    while len(names) > 1:
        merged = []
        for a in range(0, len(names), 2):
            if a + 1 == len(names):
                merged.append(names[a])
            else:
                lo, n, left = names[a]
                _, m, right = names[a + 1]
                merged.append((lo, n + m, theorem(lo, n, m, left, right)))
        names = merged
    return names[0][2]


def generate(out, name):
    n, s1, _, _, _, _, rows, options = table_data(name)
    stem = "OriginalChart" + name.upper().replace("_", "H")
    ns = BASE + "." + stem
    p = "Census." + name
    final_imports = ["OriginalChartLayout"]
    if name in EXISTING:
        final_imports += ["TrivialMaskTables", "trivial_search_" + name]
        terms = [f"good_{name}.toLayout", f"TrivialChain.{name}.cleanOptions",
                 f"bounded_of {p} (by decide +kernel)", f"⟨_,TrivialChain.{name}.indexed⟩"]
    else:
        index = [0] * n
        supports = []
        active = [[] for _ in range(n)]
        for i, (domain, value) in enumerate(options):
            xs = [x for x in range(n) if domain >> x & 1]
            assert domain < 2**n and len(xs) < 64 and i + 1 < 1024
            supports.append(len(xs) + sum(x << (6 + 9*j) for j, x in enumerate(xs)))
            for x in xs:
                y = lane(s1, lane(value, x))
                assert index[x] >> (10*y) & 1023 == 0
                index[x] |= (i + 1) << (10*y)
                active[x].append(i)
        anchors = sum(active.index(sorted(r)) << (9*j) for j, r in enumerate(rows))
        data = stem + "Data"
        write(out, data, ["OriginalChartLayout"], [
            "def decode : Index := readIndex (" + chunks(index) + " : Array (Array Nat))",
            "def support : Supports := readSupport (" + chunks(supports) + " : Array (Array Nat))",
            f"def anchors := {anchors:#x}"], ns)
        batches = []
        stride = 24
        for lo in range(0, len(options), stride):
            k = min(stride, len(options)-lo)
            mod = stem + f"S{lo:04}"
            body = []
            for key, check, join in [
                ("use", f"sparse {p} decode support", f"sparse_join {p} decode support"),
                ("zero", f"cleanBlock {p}", f"clean_join {p}")
            ]:
                pieces = []
                for x in range(lo, lo + k, 4):
                    a = min(4, lo+k-x)
                    fact = f"{key}Chunk{x}"
                    body.append(f"private theorem {fact} : {check} {x} {a}=true := by decide +kernel")
                    pieces.append((x,a,fact))
                term = merge(pieces, lambda x,a,b,l,r: f"({join} {x} {a} {b} {l} {r})")
                body.append(f"theorem {key}{lo} : {check} {lo} {k}=true := {term}")
            write(out, mod, [data], body, ns)
            final_imports.append(mod)
            batches.append((lo,k))
        def total(key, join):
            return merge([(lo,k,f"{key}{lo}") for lo,k in batches],
                         lambda x,a,b,l,r: f"({join} {x} {a} {b} {l} {r})")
        index_fact = total("use",f"sparse_join {p} decode support")
        clean_fact = total("zero",f"clean_join {p}")
        names = []
        row_facts = []
        for j in range(0, len(rows), 3):
            k = min(3,len(rows)-j)
            row_facts.append(f"private theorem layout{j} : rowBlock {p} anchors {j} {k}=true := by decide +kernel")
            names.append((j,k,f"layout{j}"))
        row_fact = merge(names,lambda x,a,b,l,r:f"(block_join (a:={a}) (b:={b}) {l} {r})")
        terms = [f"(good_checked {p} anchors {row_fact} (by decide +kernel)).toLayout",
                 f"clean_checked {p} {clean_fact}", f"bounded_of {p} (by decide +kernel)",
                 f"⟨decode,sparse_checked {p} decode support {index_fact}⟩"]
    body = [] if name in EXISTING else row_facts
    write(out, stem, final_imports, body + [f"theorem laws : TableLaws {p} := ⟨" + ",\n  ".join(terms) + "⟩",
                                            "#print axioms laws"], ns)
    return stem


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--table", choices=TABLES, action="append")
    args = parser.parse_args()
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=True)
    selected = args.table or TABLES
    mods = [generate(out, table) for table in selected]
    if selected == TABLES:
        body = ["theorem supplied_laws {p : Problem} (hp : p∈EndpointRegister.suppliedTables) : TableLaws p := by",
                "  change p ∈ ["+",".join(TABLES)+"] at hp",
                "  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp",
                "  rcases hp with " + " | ".join(["rfl"] * len(mods))]
        body.extend(f"  · exact {m}.laws" for m in mods)
        write(out, "OriginalChartAll", ["EndpointRegister",*mods], [*body,"#print axioms supplied_laws"], BASE)


if __name__ == "__main__":
    main()
