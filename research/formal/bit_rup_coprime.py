"""Generate a second kernel RUP replay of the two-option p2_5 branch.

The original conditional proof uses sparse literal membership in bit masks.
This checker uses divisibility of coprime token products. It reads the same
untrusted signed inputs and LRAT hints from the committed 77 KiB packet.
"""
import argparse
import json
import lzma
from math import isqrt, prod
from pathlib import Path
import time

from bit_rup_branch import build
from bit_rup_chunks import from_rows
from bit_rup_slice import sha

HERE = Path(__file__).resolve().parent
CASE = "BitRupP25Branch"
NS = "namespace Census.BitRup.CoprimeBench"
END = "end Census.BitRup.CoprimeBench"
OPTS = ["set_option maxRecDepth 120000", "set_option maxHeartbeats 0"]


def dictionary(name, numbers, t="Nat", default="0", stringify=str, size=16):
    """A binary lookup accesses a short leaf in a large literal table."""
    out = []
    for j in range(0, len(numbers), size):
        values = ",".join(map(stringify, numbers[j:j+size]))
        out.append(f"private def {name}P{j//size} : Array ({t}) := #[{values}]")

    def lookup(lo, hi):
        if hi-lo == 1:
            return f"({name}P{lo}[i%{size}]?).getD ({default})"
        mid = (lo+hi)//2
        return f"(if i < {mid*size} then {lookup(lo,mid)} else {lookup(mid,hi)})"

    out.append(f"def {name} (i : Nat) : {t} := {lookup(0,(len(numbers)+size-1)//size)}")
    return out


def token_values(count):
    primes = []
    n = 2
    while len(primes) < count:
        if all(n%p for p in primes if p <= isqrt(n)):
            primes.append(n)
        n += 1
    return primes


def generate(source):
    source.mkdir(parents=True, exist_ok=True)
    doc = json.loads(lzma.decompress((HERE/"trivial_search_packet.json.xz").read_bytes()))
    case, = [c for c in doc["cases"] if c["name"] == CASE]
    orig = {j: signed for j, _, signed, _ in case["initial"]}
    lr = {i: (signed, hints) for i, signed, hints in case["derived"]}
    if lr[case["target"]][0]:
        raise ValueError("terminal clause is not empty")
    leaf = sorted(orig)
    ids = leaf + sorted(lr)
    ix = {j: k for k, j in enumerate(ids)}
    raw = [orig[i] if i in orig else lr[i][0] for i in ids]
    clauses = [tuple(dict.fromkeys(2*(abs(v)-1) + int(v>0) for v in cl)) for cl in raw]
    width = 2*case["variables"]
    base = 1 << (width-1).bit_length()
    primes = token_values(width)
    modules = []
    ns, opts, end = NS, OPTS, END

    def save(name, lines):
        (source/(name+".lean")).write_text("\n".join(lines)+"\n")
        modules.append(name)

    # Reuse just the canonical signed dictionary. No proof from the other
    # arithmetic checker is imported. Compare the actual dictionary artifact
    # to the packet's established regenerated-source manifest.
    canonical = from_rows(case["variables"], orig, lr, case["target"], CASE,
                          8, True, case["input_sha256"], case["trace_sha256"])
    table, _ = canonical.split("private theorem start", 1)
    data_name = CASE + "Data"
    data_path = source/(data_name+".lean")
    data_path.write_text(table[:table.rfind("\n")+1]+f"end Census.BitRup.{CASE}\n")
    hashes = {name: digest for digest, name in
              (l.split() for l in (HERE/"trivial_search_packet.sha256").read_text().splitlines())}
    if sha(data_path) != hashes[data_path.name]:
        raise ValueError("wrong signed literal dictionary")
    modules.append(data_name)

    def step(i):
        dead = set(clauses[ix[i]])
        hs = []
        for prior in lr[i][1]:
            if prior >= i:
                raise ValueError("non-prior RUP reference")
            extra = set(clauses[ix[prior]]) - dead
            if not extra:
                return f"⟨[{','.join(map(str,hs))}],{ix[prior]}⟩"
            if len(extra) != 1:
                raise ValueError("RUP antecedent is not unit")
            u, = extra
            hs.append(ix[prior]*base+u)
            dead.add(u^1)
        raise ValueError("unterminated RUP search")

    out = ["import BitRupCoprime", ns, *opts]
    out += dictionary("token", primes)
    out += dictionary("row", [prod(primes[k] for k in cl) for cl in clauses], stringify=hex)
    out += dictionary("hints", [step(i) for i in sorted(lr)], "Step", "⟨[],0⟩", size=4)
    out += [f"def testRow (j : Nat) := let s := hints j; Coprime.test {width} token row {base} ({len(leaf)}+j) s.conflict (row ({len(leaf)}+j)) s.hints", end]
    save("BitRupCoprimeData", out)
    for j in range(0, len(lr), 8):
        count = min(8, len(lr)-j)
        save(f"PrimeSlice{j//8}", ["import BitRupCoprimeData", ns, *opts,
             f"theorem numeric{j} : (List.range {count}).all (fun k => testRow ({j}+k)) = true := by decide +kernel", end])

    acc = [1]
    for p in primes:
        acc.append(acc[-1]*p)
    save("PrimeAccData", ["import BitRupCoprimeData", ns, *opts,
         *dictionary("accum", acc, stringify=hex), "def primeTest := Coprime.tokenRow token accum", end])

    def segments(label, check, count, segment_size, group_size, dependency):
        intervals = [(start, min(segment_size, count-start), f"{label}{start}")
                     for start in range(0, count, segment_size)]
        parts = []
        for offset in range(0, len(intervals), group_size):
            module = f"Prime{label}Part{offset//group_size}"
            declarations = [
                f"theorem {decl} : Coprime.rowsOK {check} {start} {length}=true := by decide +kernel"
                for start, length, decl in intervals[offset:offset+group_size]
            ]
            save(module, [f"import {dependency}", ns, *opts, *declarations, end])
            parts.append(module)
        return parts, intervals

    def join_intervals(label, check, intervals):
        """Join verified intervals in a balanced binary proof."""
        declarations = []
        while len(intervals) > 1:
            larger = []
            for k in range(0, len(intervals), 2):
                start, left, lhs = intervals[k]
                if k+1 == len(intervals):
                    larger.append(intervals[k])
                    continue
                cut, right, rhs = intervals[k+1]
                if cut != start+left:
                    raise ValueError("gap in certificate intervals")
                length = left+right
                decl = f"{label}_{start}_{length}"
                declarations.append(
                    f"theorem {decl} : Coprime.rowsOK {check} {start} {length}=true := "
                    f"Coprime.row_join {check} {start} {left} {right} {lhs} {rhs}")
                larger.append((start, length, decl))
            intervals = larger
        return declarations, intervals[0][2]

    parts, intervals = segments("Tok", "primeTest", len(primes), 16, 6, "PrimeAccData")
    joins, token_ok = join_intervals("Tok", "primeTest", intervals)
    save("PrimeVerifiedTable", [*(f"import {m}" for m in parts),
        "import BitRupP25BranchData", ns, *opts, *joins,
        f"def table := Coprime.tokensFromAccum token accum {width} (by decide +kernel) {token_ok}",
        "def raw := Census.BitRup.BitRupP25Branch.row",
        f"def link (i : Nat) := (raw i).all (fun k => decide (k < {width})) && decide (Coprime.encode table (raw i) = row i)",
        end])

    parts, intervals = segments("Link", "link", len(clauses), 8, 5, "PrimeVerifiedTable")
    links, conn = join_intervals("Link", "link", intervals)
    tests = [(j, min(8,len(lr)-j), f"numeric{j}") for j in range(0, len(lr), 8)]
    inference, rup = join_intervals("Num", "testRow", tests)
    last, n, total, all_lr = len(clauses)-1, len(leaf), len(clauses), len(lr)
    save("PrimeIndependent", [*(f"import {m}" for m in parts),
         *(f"import PrimeSlice{j}" for j in range(len(tests))),
         ns, *opts, *links, *inference, f"""
    theorem contradiction (a : Nat → Bool) (initial : ∀i < {n}, Sparse.Satisfies a (raw i)) : False := by
      have meaning (i : Nat) (hi : i < {total}) : Coprime.Sat table a (row i) ↔ Sparse.Satisfies a (raw i) := by
        obtain ⟨b,e⟩ := Bool.and_eq_true_iff.mp (Coprime.row_at link _ i {conn} hi)
        rw [← of_decide_eq_true e]
        apply Coprime.sat_encoded
        intro k hk
        exact of_decide_eq_true (List.all_eq_true.mp b k hk)
      have go (i : Nat) (hi : i < {total}) : Coprime.Sat table a (row i) := by
        induction i using Nat.strongRecOn with
        | ind i ih =>
          by_cases first : i < {n}
          · exact (meaning i hi).mpr (initial i first)
          · let j := i - {n}
            have eq : {n}+j=i := by dsimp [j]; omega
            have lim : j < {all_lr} := by dsimp [j];omega
            apply Coprime.learned table row a {base} i (hints j) (fun k hk => ih k hk (by omega))
            simpa only [testRow,eq] using Coprime.row_at testRow {all_lr} j {rup} lim
      obtain ⟨k,h,_⟩ := (meaning {last} (by decide)).mp (go {last} (by decide))
      change k ∈ ([] : List Nat) at h
      exact List.not_mem_nil h

    #print axioms contradiction
    """,end])

    return modules


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--build", action="store_true")
    parser.add_argument("--lean", type=Path, default=HERE.parent/"lean-4.24.0-linux"/"bin"/"lean")
    args = parser.parse_args()
    modules = generate(args.output)
    print(f"Wrote {len(modules)} modules", flush=True)
    if args.build:
        start = time.monotonic()
        peak = 0
        for folder, name in ([(HERE, n) for n in ("BitRup","BitRupSparse","BitRupCoprime")] +
                             [(args.output, n) for n in modules]):
            peak = max(peak, build(args.lean, folder/(name+".lean"), args.output/"olean", 1120))
        print(f"Checked all modules in {time.monotonic()-start:.2f}s, peak {peak} KiB")
