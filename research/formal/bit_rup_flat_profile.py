"""Measure prior-ID reuse and clause widths in the complete CRUP1 upper packets."""
from array import array
from collections import Counter
from pathlib import Path
import argparse
import json
import lzma

from trivial_search_check_upper import take, words

HERE = Path(__file__).resolve().parent


def profile(directory, name):
    lengths = array("H")
    seen = set()
    with lzma.open(directory/(name+".inputs.xz"), "rt") as source:
        for line in source:
            literals, _, _ = json.loads(line)
            key = frozenset(literals)
            if key not in seen:
                seen.add(key)
                lengths.append(len(key))
    original_count = len(lengths)
    del seen
    windows = (8,32,128,512,1024)
    touched = [set() for _ in windows]
    unique = [0]*len(windows)
    frequency = Counter()
    learned = hints = cited_literals = target_literals = 0
    rows = iter(words(lzma.decompress((directory/(name+".rup.xz")).read_bytes()), b"CRUP1"))
    for length in rows:
        for _ in range(length):
            take(rows)
        n = take(rows)
        if not n:
            raise ValueError("missing final antecedent")
        frequency[n] += 1
        for _ in range(n):
            prior = take(rows)
            if prior >= len(lengths):
                raise ValueError("non-prior reference")
            hints += 1
            cited_literals += lengths[prior]
            for k, window in enumerate(windows):
                touched[k].add(prior)
                if hints%window == 0:
                    unique[k] += len(touched[k])
                    touched[k].clear()
        lengths.append(length)
        target_literals += length
        learned += 1
    return dict(table=name, original_count=original_count, learned=learned, hints=hints,
                mean_target_width=target_literals/learned, mean_cited_width=cited_literals/hints,
                hint_histogram=dict(sorted(frequency.items())),
                distinct_lookups={w:unique[k]+len(touched[k]) for k,w in enumerate(windows)})


if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("tables",nargs="*",default=["p2_5"])
    p.add_argument("--directory",type=Path,default=HERE/"trivial_search_upper_packet")
    args=p.parse_args()
    for table in args.tables:
        print(json.dumps(profile(args.directory,table),sort_keys=True),flush=True)
