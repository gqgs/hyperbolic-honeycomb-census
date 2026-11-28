"""Construct and verify finite round links at cosh(edge)=8 by hexagon regluing."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product

from waterman_link_certificate import cross, dot, hull_signature, sub

WEDGES = ((8, 8, 8), (6, 8, 6), (6, 7, 6), (6, 6, 8), (6, 6, 7))
FANS = ((1, 2, 2, 0, 0), (1, 2, 0, 1, 2), (0, 0, 4, 2, 0),
        (0, 0, 2, 3, 2), (0, 0, 0, 4, 4))
OCTANTS = tuple(product((-1, 1), repeat=3))


def half_turn(v, axis):
    """Rotate through pi about the octant diagonal; its squared norm is 3."""
    return tuple(F(2*dot(v, axis)*a, 3)-x for x, a in zip(v, axis))


def certify(faces):
    """Check strict support of every triangle against every vertex.

    Euler's equality for a simplicial 3-polytope exhausts its facets. Strict
    support, an interior origin and radial projection certify a single sphere.
    """
    vertices = set().union(*faces)
    assert len(vertices) == 30 and len(faces) == 2*len(vertices)-4
    assert all(dot(v, v) == 9 for v in vertices)
    edge_uses = Counter()
    corner_counts = defaultdict(Counter)
    for face in faces:
        a, b, c = sorted(face)
        n = cross(sub(b, a), sub(c, a))
        h = dot(a, n)
        assert h != 0
        if h < 0:
            n, h = tuple(-x for x in n), -h
        assert all(dot(n, v) < h for v in vertices-face)
        for v in face:
            u, w = sorted(face-{v})
            ij = sorted((dot(v, u), dot(v, w)))
            corner_counts[v][(*ij, dot(u, w))] += 1
        edge_uses.update(combinations(sorted(face), 2))
    assert len(edge_uses) == 84 and set(edge_uses.values()) == {2}
    hist = Counter()
    for counts in corner_counts.values():
        assert set(counts) <= set(WEDGES)
        hist[tuple(counts[t] for t in WEDGES)] += 1
    assert set(hist) <= set(FANS)
    return tuple(hist[f] for f in FANS)


def patches():
    ball = [v for v in product(range(-3, 4), repeat=3) if dot(v, v) <= 9]
    shell = {v for v in ball if dot(v, v) == 9}
    faces = hull_signature(shell, ball)
    caps = {}
    for axis in OCTANTS:
        cap = {f for f in faces if all(dot(axis, v) >= 3 for v in f)}
        uses = Counter(edge for f in cap for edge in combinations(sorted(f), 2))
        boundary = {edge for edge, k in uses.items() if k == 1}
        rotated = {tuple(sorted(half_turn(v, axis) for v in edge)) for edge in boundary}
        assert len(cap) == 10 and len(boundary) == 6 and rotated == boundary
        caps[axis] = cap
    return faces, caps


def reglue(faces, caps, chosen):
    link = faces.copy()
    for axis in chosen:
        link -= caps[axis]
        link.update(frozenset(half_turn(v, axis) for v in f) for f in caps[axis])
    return link


def regluings():
    faces, caps = patches()
    results = Counter()
    # Cube symmetries reduce the expensive hull checks to one per symmetry
    # class, but try all 256 choices and check every predicted histogram.
    symmetries = [(p, signs) for p in permutations(range(3)) for signs in OCTANTS]
    def canonical(chosen):
        return min(tuple(sorted(tuple(signs[i]*s[p[i]] for i in range(3))
                                for s in chosen)) for p, signs in symmetries)
    cache = {}
    for size in range(9):
        for chosen in combinations(OCTANTS, size):
            if any(caps[a] & caps[b] for a, b in combinations(chosen, 2)):
                continue
            counts = [sum(s[i] == sign for s in chosen) for i in range(3) for sign in (-1, 1)]
            assert max(counts) <= 2
            expected = (24-3*size, 3*size, counts.count(2), counts.count(1), counts.count(0))
            key = canonical(chosen)
            if key not in cache:
                link = reglue(faces, caps, chosen)
                cache[key] = (certify(link), frozenset(link))
            assert cache[key][0] == expected
            results[expected] += 1
    assert sum(results.values()) == 35 and len(cache) == len(results) == 6
    return {hist: (faces, results[hist]) for hist, faces in cache.values()}


if __name__ == '__main__':
    for histogram, (_, count) in sorted(regluings().items(), reverse=True):
        print(histogram, count, 'cap selections')
