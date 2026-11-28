"""Generate orbit witnesses for the ordinary archived quotient tables.

Consume the fixed actions and subgroup masks of LocalLinkSymData. The generated
proofs reread those Lean constants and the original problem tables directly.
"""
import argparse
import ast
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
N_FLAGS = 336


def slot(word, i):
    return (word >> (9 * i)) & 511


def pack(xs):
    return hex(sum(x << (9 * i) for i, x in enumerate(xs)))


def extract(source, name):
    match = re.search(r"private def " + name + r" : [^\n]*? := #?(\[[^\n]*\])", source)
    if not match:
        raise ValueError(f"Missing {name}")
    return ast.literal_eval(match.group(1))


def build(out, sym_data):
    source = sym_data.read_text()
    raw_words = []
    counts = []
    modules = []
    for c in range(4):
        acts = extract(source, f"actWords{c}")
        masks = extract(source, f"subsets{c}")
        counts.append(len(masks))
        for j, mask in enumerate(masks):
            ids = [i for i in range(len(acts)) if mask >> i & 1]
            minimum = [min(slot(acts[i], x) for i in ids) for x in range(N_FLAGS)]
            reps = sorted(set(minimum))
            rank = {x: i for i, x in enumerate(reps)}
            labels = [rank[x] for x in minimum]
            phases = [next(i for i in ids if slot(acts[i], minimum[x]) == x) for x in range(N_FLAGS)]
            assert len(reps) * len(ids) == N_FLAGS
            name = f"LocalQuotient{c}_{j:02}"
            modules.append(name)
            lines = ["import LocalQuotientData", "namespace Census.LocalQuotient", "open LocalLinkTables",
                     "set_option maxRecDepth 100000", "set_option maxHeartbeats 0", "set_option Elab.async false"]
            data = f"data{c}_{j}"
            raw_words.append(f"def {data} : Data := ⟨{pack(labels)},{pack(reps)},{pack(phases)}⟩")
            args = f"{c} ((subsets {c})[{j}]!) p{c}_{j} {data}"
            lines.append(f"private theorem start : baseTest {args}=true := by decide +kernel")
            # Keep the local comparisons independent for inexpensive sequential replay.
            chunks = []
            for x in range(0,N_FLAGS,16):
                chunks.append(f"at{x}")
                lines.append(f"private theorem at{x} : block (laneTest {args}) {x} 16=true := by decide +kernel")
            def join(xs):
                if len(xs)==1:
                    return xs[0]
                n=len(xs)//2
                return f"(block_join {join(xs[:n])} {join(xs[n:])})"
            lines.extend([f"theorem exact{c}_{j} : ∃ D : Certificate {c} ((subsets {c})[{j}]!) p{c}_{j}, ∀ x, (D.label x).val={data}.code x := precise start {join(chunks)}",
                          f"theorem cert{c}_{j} : Nonempty (Certificate {c} ((subsets {c})[{j}]!) p{c}_{j}) := ⟨exact{c}_{j}.choose⟩",
                          f"#print axioms cert{c}_{j}", "end Census.LocalQuotient",""])
            (out/(name+".lean")).write_text("\n".join(lines))
    assert counts == [6,5,6,16]
    lines = ["import LocalQuotientCheck", "namespace Census.LocalQuotient", "open LocalLinkTables EndpointRegister", *raw_words]
    lines.extend([
                  "set_option maxRecDepth 100000","set_option maxHeartbeats 0","set_option Elab.async false",
                  "def archive (c : Fin 4) : Case := c.castLE (by decide)",
                  "def offset (c : Fin 4) : Nat := ![0,6,11,17] c",
                  "private theorem bound : ∀ (c : Fin 4) (j : Fin (subsets (archive c)).length), offset c+j.val < suppliedTables.length := by decide +kernel",
                  "def original (c : Fin 4) (j : Fin (subsets (archive c)).length) : Problem := suppliedTables.get ⟨offset c+j.val,bound c j⟩",
                  "theorem original_mem (c : Fin 4) (j : Fin (subsets (archive c)).length) : original c j ∈ suppliedTables := List.get_mem _ _"])
    for c,n in enumerate(counts):
        lines.append(f"private def raw{c} : Fin (subsets (archive {c})).length → Data")
        lines.extend(f"  | ⟨{j},_⟩ => data{c}_{j}" for j in range(n))
        if n==16: lines.append("  | ⟨k+16,h⟩ => False.elim (by change k+16 < 16 at h; omega)")
    lines.append("def quotientData : (c : Fin 4) → Fin (subsets (archive c)).length → Data")
    lines.extend(f"  | ⟨{i},_⟩ => raw{i}" for i in range(4))
    lines.extend(["end Census.LocalQuotient",""])
    (out/"LocalQuotientData.lean").write_text("\n".join(lines))
    lines=["import "+m for m in modules]+["namespace Census.LocalQuotient","open LocalLinkTables EndpointRegister","set_option maxRecDepth 100000","set_option maxHeartbeats 0","set_option Elab.async false"]
    for c,n in enumerate(counts):
        lines.append(f"private theorem indexed{c} : (j : Fin (subsets (archive {c})).length) → ∃ D : Certificate (archive {c}) ((subsets (archive {c})).get j) (original {c} j), ∀ x, (D.label x).val=(quotientData {c} j).code x")
        lines.extend(f"  | ⟨{j},_⟩ => exact{c}_{j}" for j in range(n))
        if n==16: lines.append("  | ⟨k+16,h⟩ => False.elim (by change k+16 < 16 at h; omega)")
    lines.append("theorem indexed_exact : (c : Fin 4) → (j : Fin (subsets (archive c)).length) → ∃ D : Certificate (archive c) ((subsets (archive c)).get j) (original c j), ∀ x, (D.label x).val=(quotientData c j).code x")
    lines.extend(f"  | ⟨{i},_⟩ => indexed{i}" for i in range(4))
    lines.extend(["theorem indexed (c : Fin 4) (j : Fin (subsets (archive c)).length) : Nonempty (Certificate (archive c) ((subsets (archive c)).get j) (original c j)) := ⟨(indexed_exact c j).choose⟩",
                  "theorem classified (c : Fin 4) {m : Nat} (hm : m∈subsets (archive c)) : ∃ p∈suppliedTables, Nonempty (Certificate (archive c) m p) := by",
                  "  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hm",
                  "  exact ⟨original c j,original_mem c j,indexed c j⟩",
                  "#print axioms classified","end Census.LocalQuotient",""])
    (out/"LocalQuotientOriginal.lean").write_text("\n".join(lines))
    print(f"Wrote {len(modules)} table certificates and LocalQuotientOriginal.lean")


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work",type=Path,required=True)
    parser.add_argument("--sym-data",type=Path,default=HERE/"LocalLinkSymData.lean",
                        help="LocalLinkSymData.lean generated by local_link_symmetry.py")
    args=parser.parse_args()
    args.work.mkdir(parents=True,exist_ok=True)
    build(args.work,args.sym_data)
