"""Propose a smaller LRAT refutation of an adjacent-cap fiber's complement.

The Lean verifier checks the resulting proof independently of the SAT solver,
the preprocessing and the source of the proposed model list.
"""
import argparse
from collections import Counter
from hashlib import sha256
from itertools import chain
import json
import lzma
from pathlib import Path
import subprocess

from dead_options import source as geometry_rows
from p25_original import ADJACENT, read_original

HERE = Path(__file__).resolve().parent


def code(literal):
    return 2*(abs(literal)-1) + int(literal > 0)


def signed(literal):
    return (literal//2+1) * (1 if literal%2 else -1)


def prepare(seed, geometry, packet, models):
    original = read_original(packet, ADJACENT)
    facts = [(tuple(c), "orig", i) for i, (c, _, _) in enumerate(original)]
    seen = {frozenset(c) for c, _, _ in facts}
    for values, kind, hint in geometry_rows(geometry, "p1_4")[0]:
        if kind not in ("row", "clash"):
            continue
        c = tuple(map(code, values))
        if frozenset(c) not in seen:
            facts.append((c, kind, hint))
            seen.add(frozenset(c))
    facts = [((2*i+1,), "seed", i) for i in seed] + facts

    fixed = set()
    origins = []
    while True:
        previous = len(fixed)
        for c, kind, hint in facts:
            if any(v in fixed for v in c):
                continue
            free = [v for v in c if v^1 not in fixed]
            if not free:
                raise ValueError("contradictory fiber")
            if len(free) == 1:
                fixed.add(free[0])
                origins.append((free[0], c, kind, hint))
        if len(fixed) == previous:
            break
    for m in models:
        facts.append((tuple(2*i for i in range(ADJACENT.options) if m>>i & 1), "block", m))
    trimmed = []
    seen.clear()
    for c, kind, hint in facts:
        if any(v in fixed for v in c):
            continue
        residual = tuple(v for v in c if v^1 not in fixed)
        if frozenset(residual) not in seen:
            trimmed.append((residual, kind, hint, c))
            seen.add(frozenset(residual))
    print("fixed literals", len(fixed), "remaining clauses", len(trimmed), flush=True)
    return trimmed, origins


def slice_step(row, target, refs):
    # The falsifying assumptions of the target have reason zero.
    false = {k: 0 for k in target}
    reasons = {}
    for ref in refs:
        antecedent = row[ref]
        remaining = [u for u in antecedent if u not in false]
        if not remaining:
            final = ref
            break
        if len(remaining) != 1:
            raise ValueError("antecedent is not a unit")
        literal, = remaining
        if literal^1 not in false:
            false[literal^1] = ref
            reasons[ref] = (literal, [(k, false[k]) for k in antecedent if k != literal])
    else:
        raise ValueError("missing final conflict")
    needed = set()
    assumptions = set()
    work = [(k, false[k]) for k in row[final]]
    while work:
        literal, reason = work.pop()
        if not reason:
            assumptions.add(literal)
        elif reason not in needed:
            needed.add(reason)
            work.extend(reasons[reason][1])
    units = [(ref, reasons[ref][0]) for ref in reasons if ref in needed]
    smaller = tuple(k for k in target if k in assumptions)
    return smaller, (units, final)


def refutation(folder, solver, trimmed):
    cnf, lrat = folder/"p14conditional.cnf", folder/"p14conditional.lrat"
    with cnf.open("w") as f:
        print("p cnf", ADJACENT.options, len(trimmed), file=f)
        for c, _, _, _ in trimmed:
            print(*map(signed, c), 0, file=f)
    command = [str(solver), "-q", "--no-binary", "--lrat", str(cnf), str(lrat)]
    result = subprocess.run(command, capture_output=True, timeout=60)
    if result.returncode != 20:
        raise ValueError(f"expected UNSAT, got solver status {result.returncode}")
    n = len(trimmed)
    row = {i+1:c for i, (c, _, _, _) in enumerate(trimmed)}
    proof = {}
    with lrat.open() as f:
        for line in f:
            parts = line.split()
            if parts[1] == "d":
                continue
            values = list(map(int, parts))
            idx = values[0]
            sep = values.index(0, 1)
            refs = values[sep+1:-1]
            if not refs or any(ref <= 0 or ref >= idx for ref in refs):
                raise ValueError("expected strictly backward RUP hints")
            target = tuple(map(code, values[1:sep]))
            row[idx], proof[idx] = slice_step(row, target, refs)
            if not row[idx]:
                break
        else:
            raise ValueError("no empty clause")
    derived = {idx}
    stack = [idx]
    inputs = set()
    while stack:
        units, final = proof[stack.pop()]
        for ref in chain((r for r, _ in units), [final]):
            if ref <= n:
                inputs.add(ref)
            elif ref not in derived:
                derived.add(ref)
                stack.append(ref)
    print("retained input types", dict(Counter(trimmed[j-1][1] for j in inputs)),
          "consequences", len(derived), "references", sum(1+len(proof[j][0]) for j in derived),
          flush=True)
    return sorted(inputs), sorted(derived), row, proof


def compile_core(folder, seed, solver, geometry, packet, model_file):
    if any(i < 0 or i >= ADJACENT.options for i in seed) or len(set(seed)) != len(seed):
        raise ValueError("invalid seed charts")
    folder.mkdir(parents=True, exist_ok=True)
    listed = map(int, model_file.read_text().splitlines())
    models = [m for m in listed if all(m>>i & 1 for i in seed)]
    trimmed, origins = prepare(seed, geometry, packet, models)
    for iteration in range(3):
        inputs, derived, row, proof = refutation(folder, solver, trimmed)
        if iteration < 2:
            trimmed = [trimmed[j-1] for j in inputs]
    renumber = {old:i for i, old in enumerate(inputs+derived)}
    extras = []
    extra_ids = {}
    model_ids = {m:i for i, m in enumerate(models)}
    def source(kind, hint, c):
        if kind == "orig":
            return [0, hint]
        if kind == "seed":
            return [2, hint]
        if kind == "block":
            return [3, model_ids[hint]]
        key = (kind, hint, c)
        if key not in extra_ids:
            extra_ids[key] = len(extras)
            extras.append([kind, hint, list(c)])
        return [1, extra_ids[key]]
    units = [[u, source(kind, hint, c)] for u, c, kind, hint in origins]
    initial = []
    for j in inputs:
        residual, kind, hint, c = trimmed[j-1]
        initial.append([source(kind, hint, c), list(residual)])
    learned = []
    for j in derived:
        uses, final = proof[j]
        learned.append([list(row[j]), [[renumber[r], u] for r, u in uses], renumber[final]])
    return dict(seed=list(seed), keys=[[i for i in range(ADJACENT.options) if m>>i & 1] for m in models],
                units=units, extra=extras, inputs=initial, learned=learned)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("geometry", type=Path)
    cli.add_argument("original", type=Path)
    cli.add_argument("masks", type=Path)
    cli.add_argument("scratch", type=Path)
    cli.add_argument("output", type=Path)
    cli.add_argument("--charts", nargs="+", type=int, default=[1, 410])
    cli.add_argument("--solver", type=Path, default=HERE.parent/"lean-4.24.0-linux/bin/cadical")
    args = cli.parse_args()
    doc = compile_core(args.scratch, args.charts, args.solver, args.geometry, args.original, args.masks)
    data = lzma.compress(json.dumps(doc, separators=(",",":")).encode())
    args.output.write_bytes(data)
    print(len(data), sha256(data).hexdigest(), flush=True)
