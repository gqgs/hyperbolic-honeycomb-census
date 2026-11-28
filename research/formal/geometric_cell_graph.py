"""Recompute and check the three prototype distance arrays in GeometricCellGraph.lean."""
from collections import deque
from itertools import permutations, product
from pathlib import Path
import re


def prototype_sites():
    tetra = [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]
    truncated = [tuple(2*x+y for x, y in zip(a, b)) for a in tetra for b in tetra if a != b]
    octa = [v for v in product(range(-2, 3), repeat=3) if sum(x*x for x in v) == 5]
    return [(5, tetra), (9, truncated), (6, octa)]


def heights(denominator, sites):
    def cosine(x, y):
        numerator = denominator**2 - 7 * sum(a*b for a, b in zip(x, y))
        gap = denominator**2 - 7 * sum(a*a for a in x)
        value, remainder = divmod(numerator, gap)
        assert remainder == 0
        return value

    def advance(x, a, b):
        factor, remainder = divmod(cosine(a, b) - 8, 7)
        assert remainder == 0
        return tuple(w + factor * (v-u) for u, v, w in zip(x, a, b))

    rows = [(x, *order) for x in sites
            for order in permutations([a for a in sites if cosine(x, a) == 8])]
    distances = {rows[0]: 0}
    queue = deque(distances)
    while queue:
        row = queue.popleft()
        x, a, b, c = row
        for other in ((a, x, advance(x, a, b), advance(x, a, c)),
                      (x, b, a, c), (x, a, c, b)):
            if other not in distances:
                distances[other] = distances[row] + 1
                queue.append(other)
    assert distances.keys() == set(rows)
    return [distances[r] for r in rows]


def main():
    source = Path(__file__).with_name("GeometricCellGraph.lean").read_text()
    for (den, sites), name in zip(prototype_sites(), ("tetra", "truncatedTetra", "truncatedOcta")):
        listed = re.search(r"\| \." + name + r" => #\[([0-9,]+)\]", source)
        expected = heights(den, sites)
        if not listed or list(map(int, listed[1].split(","))) != expected:
            raise ValueError(f"{name} distance array differs")
        print(f"{name}: {len(expected)} rows, maximum distance {max(expected)}")


if __name__ == "__main__":
    main()
