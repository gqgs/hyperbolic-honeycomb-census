"""Recover checked polygon implications from a row-choice tree at chart 342.

The binary tree supplies split rows and child-presence bits. Every skipped
alternative must be contradicted by the original domains or polygon orders.
The returned rules are proposals for the Lean checker in DirectGeometryRules.
"""
from collections import Counter
import json
import lzma
from pathlib import Path

from p05_upper_python import Geometry
from three_cap_positive import table_data

HERE = Path(__file__).resolve().parent
CHART = 342
TABLE = "p1_4"


def ones(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask -= low


def proof(tree, seed=None):
    if seed is None:
        seed = 1 << CHART
    *_, rows, options = table_data(TABLE)
    geometry = Geometry(TABLE)
    geometry.precompute()
    moves = [{start: end for start, end, _ in option} for option in geometry.moves]
    lookup = {(start, end): i for i, move in enumerate(moves)
              for start, end in move.items()}
    rules = []
    indices = {}
    nodes = []
    pointer = 0

    def store(premises, conclusion, witness):
        key = (premises, conclusion)
        if key not in indices:
            indices[key] = len(rules)
            rules.append([premises, conclusion, witness])
        return indices[key]

    def incompatible(i, j):
        """Prove an incompatibility, using primitive closures for derived pairs."""
        i, j = sorted((i, j))
        pair = (1 << i) | (1 << j)
        if (pair, 0) in indices:
            return indices[pair, 0]
        if geometry.clash[i] >> j & 1:
            shared = options[i][0] & options[j][0]
            flag = (shared & -shared).bit_length() - 1
            return store(pair, 0, ["c", i, j, flag])
        tape, closed = closure(pair, use_derived_pairs=False)
        if closed is not None:
            raise ValueError(("uncertified incompatible pair", i, j))
        return store(pair, 0, ["d", tape])

    def closure(mask, use_derived_pairs):
        """Return a replayable implication tape and its forced mask or contradiction."""
        tape = []
        conflicts = geometry.pairs if use_derived_pairs else geometry.clash
        while True:
            selected = list(ones(mask))
            for i in selected:
                conflict = mask & conflicts[i]
                if conflict:
                    j = (conflict & -conflict).bit_length() - 1
                    tape.append(incompatible(i, j))
                    return tape, None

            owner = {flag: i for i in selected for flag in moves[i]}
            for start in owner:
                tail = start
                route = []
                for _ in range(geometry.period[start] - 1):
                    if tail not in owner:
                        break
                    i = owner[tail]
                    route.append(i)
                    tail = moves[i][tail]
                else:
                    # Only the last transition in this polygon is missing.
                    closing = lookup.get((tail, start))
                    if closing is not None and mask >> closing & 1:
                        continue
                    premises = sum(1 << i for i in set(route))
                    conclusion = 1 << closing if closing is not None else 0
                    tape.append(store(premises, conclusion, ["h", start, route, tail, closing]))
                    if not conclusion:
                        return tape, None
                    mask |= conclusion
                    break
            else:
                return tape, mask

    def visit(mask):
        nonlocal pointer
        row_index = tree[pointer]
        pointer += 1
        if row_index == len(rows):
            if any((row & mask).bit_count() != 1 for row in geometry.row_masks):
                raise ValueError("terminal does not determine one choice in every row")
            # Lean separately computes leaf p mask against the original selector.
            nodes.append([mask, 1, row_index, []])
            return len(nodes), 1

        row = rows[row_index]
        width = (len(row) + 7) // 8
        children = int.from_bytes(tree[pointer:pointer + width], "little")
        pointer += width
        branches = []
        total = 0
        for j, i in enumerate(row):
            tape, closed = closure(mask | (1 << i), use_derived_pairs=True)
            present = bool(children >> j & 1)
            if present != (closed is not None):
                raise ValueError(("row bitmap disagrees with original polygon constraints", row_index, i))
            if closed is None:
                branches.append([0, tape])
            else:
                child, count = visit(closed)
                total += count
                branches.append([child, tape])
        # Positive child references point strictly backwards in the finished table.
        nodes.append([mask, total, row_index, branches])
        return len(nodes), total

    initial_tape, start = closure(seed, use_derived_pairs=True)
    if start is None:
        raise ValueError("the requested chart is inconsistent")
    root, count = visit(start)
    if pointer != len(tree):
        raise ValueError("trailing tree bytes")
    print("facts", len(rules), Counter(rule[2][0] for rule in rules),
          "nodes", len(nodes), "edges", sum(len(node[3]) for node in nodes),
          "branch steps", sum(len(tape) for node in nodes for _, tape in node[3]),
          "root", root, count, flush=True)
    return dict(facts=rules, nodes=nodes, root=initial_tape)


def rebuild_hints(work, chart=CHART):
    """Reproduce the stored row order with the independent native search."""
    import os
    import subprocess
    from p05_upper_rows import raw
    from trivial_search import decoded

    source = (HERE / "p05_upper_hints.cpp").read_text()
    marker = "    s.emit(root);"
    if source.count(marker) != 1:
        raise ValueError("the empty-root generator entry point has changed")
    if not isinstance(chart,int) or not 0<=chart<len(table_data(TABLE)[-1]):
        raise ValueError("invalid original chart")
    conditioned = f'    if (!s.install(root,{chart})) throw runtime_error("root inconsistent"); s.emit(root);'
    generated = work / f"anchor{chart}.cpp"
    generated.write_text(source.replace(marker, conditioned))
    program = work / f"anchor{chart}"
    subprocess.run([os.environ.get("CXX", "c++"), "-O3", "-std=c++17",
                    "-I", str(HERE), str(generated), "-o", str(program)], check=True)
    target = work / f"anchor{chart}.bin"
    subprocess.run([str(program), str(target)], input=raw(decoded("p1_4")), check=True)
    return target.read_bytes()


if __name__ == "__main__":
    import argparse
    from tempfile import TemporaryDirectory

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--regenerate", action="store_true",
                        help="independently regenerate and compare the 1,604-byte hints")
    parser.add_argument("--json", type=Path,
                        help="optional compressed audit transcript of concrete proof terms")
    args = parser.parse_args()
    packet = (HERE / "p14_direct_chart342.bin").read_bytes()
    if args.regenerate:
        with TemporaryDirectory(prefix="p14-chart342-") as td:
            if rebuild_hints(Path(td)) != packet:
                raise ValueError("independent regeneration disagrees with the stored hints")
    doc = proof(packet)
    if args.json:
        args.json.write_bytes(lzma.compress(json.dumps(doc, separators=(",", ":")).encode()))
