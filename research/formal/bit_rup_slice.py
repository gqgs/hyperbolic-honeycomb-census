"""Extract a closed RUP dependency slice from a DIMACS formula and ASCII LRAT.

All input and learned clause IDs in the manifest retain the one-based LRAT
number. The Lean certificate uses a dense local dictionary and an increasing
renaming of the variables that occur in the slice. The only trusted finite
computation is Lean's kernel reduction in the emitted batch theorem.
"""
from __future__ import annotations

import argparse
from hashlib import sha256
from pathlib import Path
import mmap


def header(path):
    with path.open("rb") as stream:
        for line in stream:
            if line.startswith(b"p cnf "):
                _, _, variables, clauses = line.split()
                return int(variables), int(clauses)
    raise ValueError("DIMACS header missing")


def backward(trace, last, inputs, stats_only=False):
    """A backward scan retains dependencies without retaining 22M hint IDs."""
    needed = {last}
    initial = set()
    rows = {}
    learned = hints = longest = 0
    with trace.open("rb") as stream, mmap.mmap(stream.fileno(), 0, access=mmap.ACCESS_READ) as buf:
        stop = len(buf)
        if last <= inputs + 32768:
            # Early pilots should not page through the tail of a huge trace.
            for line in stream:
                parts = line.split(maxsplit=2)
                if int(parts[0]) == last and parts[1] != b"d":
                    stop = stream.tell()
                    break
        while stop > 0 and buf[stop-1] in b"\r\n":
            stop -= 1
        while stop > 0 and needed:
            start = buf.rfind(b"\n", 0, stop) + 1
            sep = buf.find(b" ", start, stop)
            if sep < 0:
                raise ValueError("malformed LRAT line")
            idx = int(buf[start:sep])
            if idx in needed and buf[sep+1] != ord("d"):
                pieces = list(map(int, buf[sep+1:stop].split()))
                if not pieces or pieces[-1] != 0:
                    raise ValueError(f"malformed LRAT row {idx}")
                end = pieces.index(0)
                deps = pieces[end+1:-1]
                if not deps or any(j <= 0 or j >= idx for j in deps):
                    raise ValueError(f"non-RUP or forward hint at row {idx}")
                needed.remove(idx)
                initial.update(j for j in deps if j <= inputs)
                needed.update(j for j in deps if j > inputs)
                if not stats_only:
                    rows[idx] = (pieces[:end], deps)
                learned += 1
                hints += len(deps)
                longest = max(longest,len(deps))
            stop = start - 1
    if needed:
        raise ValueError(f"unresolved LRAT clause {min(needed)}")
    return initial, rows, (learned, hints, longest)


def read_cnf(path, wanted):
    found = {}
    position = 0
    pending = []
    with path.open("rb") as source:
        for line in source:
            if line.startswith((b"c",b"p")):
                continue
            for token in line.split():
                n = int(token)
                if n:
                    pending.append(n)
                else:
                    position += 1
                    if position in wanted:
                        found[position] = pending
                    pending = []
    if pending or set(found) != wanted:
        raise ValueError("bad DIMACS clause boundary or missing input")
    return found


def sha(path):
    with path.open("rb") as stream:
        state = sha256()
        for chunk in iter(lambda: stream.read(1 << 20), b""):
            state.update(chunk)
        return state.hexdigest()


def array(xs, cols=12):
    values = list(map(str,xs))
    return "#[\n  " + ",\n  ".join(",".join(values[b:b+cols]) for b in range(0,len(values),cols)) + "]"


def emit(cnf, lrat, last, name, sparse=False):
    nv, nc = header(cnf)
    initial, rows, (nlearned, nhints, longest) = backward(lrat,last,nc)
    base = read_cnf(cnf,initial)
    ordered = sorted(base) + sorted(rows)
    local = {n:i for i,n in enumerate(ordered)}
    clauses = [base[i] if i in base else rows[i][0] for i in ordered]
    variables = sorted(set(abs(v) for c in clauses for v in c))
    if any(v > nv for v in variables):
        raise ValueError("variable exceeds DIMACS header")
    dense = {v:i for i,v in enumerate(variables)}
    width = max(1,(2*len(variables)-1).bit_length())
    def mask(c):
        m = 0
        for lit in c:
            m |= 1 << (2*dense[abs(lit)] + int(lit>0))
        return m
    masks = list(map(mask,clauses))
    witnesses = []
    for idx in sorted(rows):
        dead = masks[local[idx]]
        steps = []
        for n in rows[idx][1]:
            j = local[n]
            rem = masks[j] & ~dead
            if rem == 0:
                witnesses.append("⟨[" + ",".join(map(str,steps)) + f"],{j}⟩")
                break
            if rem & (rem-1):
                raise ValueError(f"hint {n} in row {idx} is not unit")
            u = rem.bit_length()-1
            dead |= 1 << (u^1)
            steps.append((j << width) | u)
        else:
            raise ValueError(f"no conflict in row {idx}")
    ns = len(base)
    total = len(masks)
    if sparse:
        source = array(("[" + ",".join(str(2*dense[abs(v)]+int(v>0)) for v in sorted(set(c),key=abs)) + "]" for c in clauses),4)
        namespace = "Sparse."
        ty = "List Nat"
        size = 1<<width
        body = "Satisfies"
        default = "[]"
    else:
        source = array((hex(m) for m in masks),4)
        namespace = ""
        ty = "Nat"
        size = width
        body = "Sat"
        default = "0"
    return f"""import BitRup{"Sparse" if sparse else ""}

/-! Generated by bit_rup_slice.py. Closed LRAT dependency slice ending at row {last}.
DIMACS SHA-256 {sha(cnf)}. ASCII LRAT SHA-256 {sha(lrat)}.
{ns} original clauses, {nlearned} derived rows, {nhints} cited antecedents, maximum {longest} in one row.
Initial variables and row numbers below recover the exact positions in the source files. -/
namespace Census.BitRup.{name}
set_option maxRecDepth 100000
set_option maxHeartbeats 0

-- Zero-based original variable of each dense local variable.
def variables : Array Nat := {array(v-1 for v in variables)}
-- One-based original DIMACS/LRAT ID of each local clause.
def ids : Array Nat := {array(ordered)}
def masks : Array ({ty}) := {source}
def steps : Array Step := {array(witnesses,1)}

def row (i : Nat) := masks[i]?.getD {default}
def witness (i : Nat) := steps[i-{ns}]?.getD ⟨[],0⟩
def relabel (a : Nat → Bool) (i : Nat) := a (variables[i]?.getD 0)

theorem checked : {namespace}batch row {size} witness {ns} {nlearned} = true := by decide +kernel

theorem consequence (a : Nat → Bool) (initial : ∀ i < {ns}, {namespace if sparse else ""}{body} (relabel a) (row i)) :
    {namespace if sparse else ""}{body} (relabel a) (row {total-1}) := by
  apply {namespace}replay (relabel a) row {size} {ns} {total} witness initial _ _ (by decide)
  intro i lo hi
  exact {namespace}batch_at checked lo hi

#print axioms consequence
end Census.BitRup.{name}
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cnf", type=Path)
    parser.add_argument("lrat", type=Path)
    parser.add_argument("--target", type=int, required=True)
    parser.add_argument("--name", default="P25Slice")
    parser.add_argument("--sparse", action="store_true")
    parser.add_argument("--output", type=Path)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--stats", action="store_true")
    args = parser.parse_args()
    if args.stats:
        _, n = header(args.cnf)
        original, _, lengths = backward(args.lrat,args.target,n,True)
        print("Original clauses:",len(original),"learned, hints, maximum:",*lengths)
        return
    result = emit(args.cnf,args.lrat,args.target,args.name,args.sparse)
    if args.output is None:
        print(result,end="")
    elif args.check:
        if args.output.read_text() != result:
            raise SystemExit(f"stale {args.output}")
    else:
        args.output.write_text(result)

if __name__ == "__main__":
    main()
