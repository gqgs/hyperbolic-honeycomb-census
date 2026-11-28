"""Enumerate finite-volume Coxeter tetrahedra and test their ordinary ring masks.

Run with Python 3.9+; --json emits the exact determinant vectors for every mask.
Radical coefficient index i encodes the subset of (sqrt(2),sqrt(3),sqrt(5))
in the binary expansion of i. Integer arithmetic only.
"""
import argparse
import itertools
import json
from collections import Counter
from functools import lru_cache
from math import isqrt, prod

RADICANDS = (1, 2, 3, 6, 5, 10, 15, 30)
PAIRS = tuple(itertools.combinations(range(4), 2))
TRIPLES = tuple(itertools.combinations(range(4), 3))
RELABEL = tuple(
    tuple(PAIRS.index(tuple(sorted((p[i], p[j])))) for i, j in PAIRS)
    for p in itertools.permutations(range(4))
)


def element(a=0, b=0, c=0, e=0):
    return (a, b, c, 0, e, 0, 0, 0)


ZERO, ONE, FOUR = element(), element(1), element(4)
OFF = {2: ZERO, 3: element(-2), 4: element(b=-2),
       5: element(-1, e=-1), 6: element(c=-2)}


def combine(x, y, scale=1):
    return tuple(a + scale*b for a, b in zip(x, y))


@lru_cache(maxsize=32768)
def multiply(x, y):
    result = [0] * 8
    for i, a in enumerate(x):
        if a:
            for j, b in enumerate(y):
                result[i ^ j] += a * b * RADICANDS[i & j]
    return tuple(result)


@lru_cache(maxsize=65536)
def determinant(rows):
    if not rows:
        return ONE
    result = ZERO
    for j, entry in enumerate(rows[0]):
        if entry != ZERO:
            minor = tuple(row[:j] + row[j+1:] for row in rows[1:])
            result = combine(result, multiply(entry, determinant(minor)), (-1)**j)
    return result


@lru_cache(maxsize=None)
def sign(x):
    if x == ZERO:
        return 0
    denominator = 256
    while True:
        lower = upper = 0
        for coefficient, d in zip(x, RADICANDS):
            a = isqrt(d * denominator**2)
            b = a + (a*a != d * denominator**2)
            u, v = coefficient*a, coefficient*b
            lower += min(u, v)
            upper += max(u, v)
        if lower > 0 or upper < 0:
            return 1 if lower > 0 else -1
        denominator *= 2


def matrix(labels):
    rows = [[FOUR if i == j else ZERO for j in range(4)] for i in range(4)]
    for (i, j), label in zip(PAIRS, labels):
        rows[i][j] = rows[j][i] = OFF[label]
    return tuple(map(tuple, rows))


def canonical(labels):
    return min(tuple(labels[i] for i in indices) for indices in RELABEL)


def enumerate_families():
    families = {}
    labelled = 0
    for labels in itertools.product(range(2, 7), repeat=6):
        rows = matrix(labels)
        minors = [sign(determinant(tuple(tuple(rows[i][j] for j in ids) for i in ids)))
                  for ids in TRIPLES]
        if min(minors) < 0 or sign(determinant(rows)) >= 0:
            continue
        labelled += 1
        key = canonical(labels)
        families[key] = 'compact' if min(minors) == 1 else 'paracompact'
    return labelled, families


def mask_results(labels):
    rows = matrix(labels)
    det_a = determinant(rows)
    for mask in itertools.product((0, 1), repeat=4):
        if not any(mask):
            continue
        m = tuple(map(element, mask))
        bordered = tuple(row + (bit,) for row, bit in zip(rows, m)) + (m + (ZERO,),)
        det_b = determinant(bordered)
        # det A < 0, so a material seed (h < 0) has det B < 0.
        assert sign(det_b) <= 0
        obstruction = combine(tuple(14*a for a in det_b), det_a, -1)
        yield dict(mask=''.join(map(str, mask)), detA=det_a, detB=det_b,
                   obstruction=obstruction, ideal=(det_b == ZERO))


def residue(x, prime, roots):
    weights = [prod(root for j, root in enumerate(roots) if i & (1 << j))
               for i in range(8)]
    return sum(a * w for a, w in zip(x, weights)) % prime


def modular_witness(families):
    # A single evaluation homomorphism with nonzero product certifies every
    # obstruction simultaneously. Search deterministically for a small one.
    for prime in range(7, 20000):
        if any(prime % i == 0 for i in range(2, isqrt(prime) + 1)):
            continue
        roots = [next((i for i in range(1, prime) if i*i % prime == d), None)
                 for d in (2, 3, 5)]
        if None in roots:
            continue
        products = {k: prod(residue(r['obstruction'], prime, roots)
                            for r in rows) % prime for k, rows in families.items()}
        if all(products.values()):
            return prime, roots, products
    raise ValueError('No common modular witness in search range')


def verify_modular_products(records, prime, roots, products):
    # Rebuild the scalar matrices directly, independently of ring multiplication
    # and cofactor expansion. The Leibniz formula is only 5! terms here.
    perm_signs = {}
    for n in (4, 5):
        perm_signs[n] = [(p, (-1)**sum(p[i] > p[j] for i, j in
                                       itertools.combinations(range(n), 2)))
                         for p in itertools.permutations(range(n))]

    def det(rows):
        return sum(sign * prod(row[j] for row, j in zip(rows, p))
                   for p, sign in perm_signs[len(rows)]) % prime

    r2, r3, r5 = roots
    coeff = {2: 0, 3: -2, 4: -2*r2, 5: -1-r5, 6: -2*r3}
    for key, masks in records.items():
        rows = [[4 if i == j else 0 for j in range(4)] for i in range(4)]
        for (i, j), label in zip(PAIRS, key):
            rows[i][j] = rows[j][i] = coeff[int(label)]
        a = det(rows)
        total = 1
        for record in masks:
            m = list(map(int, record['mask']))
            b = det([row+[v] for row, v in zip(rows, m)] + [m+[0]])
            assert a == residue(record['detA'], prime, roots)
            assert b == residue(record['detB'], prime, roots)
            total = total * (14*b-a) % prime
        assert total == products[key] != 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--json', action='store_true')
    args = parser.parse_args()
    labelled, families = enumerate_families()
    records = {''.join(map(str, labels)): list(mask_results(labels)) for labels in sorted(families)}
    counts = Counter(families.values())
    ideal = sum(r['ideal'] for rows in records.values() for r in rows)
    matches = sum(r['obstruction'] == ZERO for rows in records.values() for r in rows)
    assert (labelled, counts['compact'], counts['paracompact'], ideal, matches) == (392, 9, 23, 45, 0)
    p, roots, products = modular_witness(records)
    verify_modular_products(records, p, roots, products)
    assert (p, roots, prod(products.values()) % p) == (239, [99, 106, 31], 118)
    if args.json:
        print(json.dumps(dict(basis=RADICANDS, prime=p, roots=roots, families=records,
                              products=products), indent=2))
        return
    print(f'{5**6} labelings, {labelled} accepted; {dict(counts)}')
    print(f'{sum(map(len, records.values()))} masks, {ideal} ideal, {matches} edge matches')
    print(f'prime {p}, roots {roots}, global product {prod(products.values()) % p}')
    for labels, kind in sorted(families.items()):
        key = ''.join(map(str, labels))
        print(key, kind, sum(r['ideal'] for r in records[key]), products[key])


if __name__ == '__main__':
    main()
