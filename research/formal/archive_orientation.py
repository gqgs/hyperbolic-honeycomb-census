"""Certify archive parity using one rooted fiber of the minimized rank machine.

Compare the static three-rank parity obstruction with the archived bad-option
mask. For each surviving marking, explicitly distinguish the opposite-color
roots by observed tag words. The input consists of the original rank tables
and archived masks. No full-minimization implementation is used.
"""
from collections import Counter, deque
from pathlib import Path
import argparse
import json
import lzma
import re

from archive_colors import archive_cases, lane
from three_cap_positive import table_data

HERE = Path(__file__).resolve().parent


def walk(moves, root, word):
    for rank in word:
        root = moves[rank][root]
    return root


def separating(moves, labels, a, b):
    """Find an observed word distinguishing two roots, or None if bisimilar."""
    previous = {(a, b): None}
    todo = deque([(a, b)])
    while todo:
        pair = todo.popleft()
        if labels[pair[0]] != labels[pair[1]]:
            word = []
            while previous[pair] is not None:
                pair, rank = previous[pair]
                word.append(rank)
            return tuple(reversed(word))
        for rank, step in enumerate(moves):
            after = step[pair[0]], step[pair[1]]
            if after not in previous:
                previous[after] = pair, rank
                todo.append(after)
    return None


def table(name, n, fixed, tags, machines):
    from_raw = lambda word: [lane(word, x) for x in range(n)]
    local = list(map(from_raw, fixed))
    labels = [t % 7 for t in from_raw(tags)]
    paths = {0: ()}
    queue = deque([0])
    odd = None
    while queue:
        x = queue.popleft()
        for r, step in enumerate(local, 1):
            y = step[x]
            if y not in paths:
                paths[y] = (*paths[x], r)
                queue.append(y)
            elif (len(paths[x]) - len(paths[y])) % 2 == 0 and odd is None:
                odd = (*paths[x], r, *reversed(paths[y]))
    if len(paths) != n:
        raise ValueError("disconnected positive-rank table")

    _, _, _, _, _, _, _, options = table_data(name)
    if odd is not None:
        assert len(odd) % 2 == 1 and walk([None, *local], 0, odd) == 0
        bad = (1 << len(options)) - 1
        colors = 0
        anchors = []
        tests = []
    else:
        colors = sum((len(paths[x]) % 2) << x for x in range(n))
        assert all((colors >> x ^ colors >> v[x]) & 1 for v in local for x in range(n))
        bad = sum(1 << i for i, (domain, value) in enumerate(options)
                  if any(domain >> x & 1 and not ((colors >> x ^ colors >> lane(value,x)) & 1)
                         for x in range(n)))
        # Keep only opposite-color roots surviving the common positive-rank tests.
        anchors = [i for i in range(n) if colors >> i & 1]
        tests = []
        for y in anchors[:]:
            if y not in anchors:
                continue
            w = separating(local, labels, 0, y)
            if w is not None:
                refs = labels[walk(local, 0, w)]
                anchors = [i for i in anchors if labels[walk(local, i, w)] == refs]
                tests.append([r+1 for r in w])

    supplied = (HERE / "Register" / ("G"+name[1:]+".lean")).read_text()
    old = int(re.search(r"^def badG\S+ : Nat := (\d+)", supplied, re.M)[1])
    if old != bad:
        raise ValueError(f"{name}: archived bad-option mask disagrees with original-rank parity")
    witness = []
    lengths = Counter()
    for m, endpoint in machines:
        if m & bad:
            continue
        if odd is not None:
            raise ValueError("unexpected survivor on a nonbipartite local graph")
        full = [from_raw(endpoint), *local]
        assert all((colors >> x ^ colors >> full[0][x]) & 1 for x in range(n))
        dynamic = []
        for y in anchors:
            w = separating(full, labels, 0, y)
            if w is None:
                raise ValueError(f"{name}/{m}: opposite colors identified after minimization")
            assert labels[walk(full, 0, w)] != labels[walk(full, y, w)]
            dynamic.append(w)
            lengths[len(w)] += 1
        witness.append([m, dynamic])
    print(name, "total", len(machines), "bipartite", len(witness), "local odd", odd,
          "anchors", anchors, "positive tests", len(tests), "word lengths", dict(lengths), flush=True)
    return {"name": name, "bad": bad, "colors": colors, "odd": odd, "anchors": anchors,
            "tests": tests, "witness": witness}


def full():
    return [table(*data) for data in archive_cases()]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    records = full()
    if args.output:
        args.output.write_bytes(lzma.compress(json.dumps(records, separators=(",", ":")).encode()))
