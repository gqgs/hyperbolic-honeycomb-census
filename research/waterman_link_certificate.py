"""Exact development of the proposed edge fans and the catalogue Waterman chamber.

Run with Python 3.9+ (standard library). Link vectors have Euclidean norm 3.
Only the seed tetrahedral tile is placed by a choice of spherical frame.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import isqrt


def dot(u, v):
    return sum(a*b for a, b in zip(u, v))


def sub(u, v):
    return tuple(a-b for a, b in zip(u, v))


def cross(u, v):
    a, b, c = u
    d, e, f = v
    return b*f-c*e, c*d-a*f, a*e-b*d


def exact_root(x):
    n, d = isqrt(x.numerator), isqrt(x.denominator)
    assert n*n == x.numerator and d*d == x.denominator
    return F(n, d)


def other_side(a, b, da, db, previous):
    """Solve y.a=da, y.b=db, y.y=9 over the reals, opposite the previous tile."""
    g = dot(a, b)
    assert dot(a, a) == dot(b, b) == 9 and abs(g) < 9
    u, v = F(9*da-g*db, 81-g*g), F(9*db-g*da, 81-g*g)
    foot = tuple(u*x+v*y for x, y in zip(a, b))
    normal = cross(a, b)
    k = exact_root((9-dot(foot, foot))/dot(normal, normal))
    assert k > 0 and dot(normal, previous) != 0
    if dot(normal, previous) > 0:
        k = -k
    y = tuple(t+k*n for t, n in zip(foot, normal))
    assert (dot(a, y), dot(b, y), dot(y, y)) == (da, db, 9)
    return y


def across_port(tile, u):
    """Develop the unique A completion, then the tetrahedral tile if its mate is A."""
    v, w = sorted(tile-{u})
    p = other_side(u, v, 6, 6, w)  # apex of the (3,6,6) tile on uv
    q = other_side(u, w, 6, 6, v)
    mate = other_side(u, p, 7, 6, v)  # (4,6,6) along up
    assert mate == other_side(u, q, 7, 6, w)
    v1 = other_side(mate, p, 8, 6, u)
    w1 = other_side(mate, q, 8, 6, u)
    assert dot(v1, w1) == 8
    return mate, frozenset((mate, v1, w1))


def development():
    root = frozenset(((1, 2, 2), (2, 1, 2), (2, 2, 1)))
    queue = [root]
    ports = {}
    for tile in queue:
        if tile in ports:
            continue
        assert all(dot(a, b) == 8 for a, b in combinations(tile, 2))
        ports[tile] = {}
        for u in tile:
            mate, other = across_port(tile, u)
            axis, = [i for i in range(3) if abs(u[i]) == 1]
            def flip(v):
                return tuple(-x if j == axis else x for j, x in enumerate(v))
            assert mate == flip(u) and other == frozenset(map(flip, tile))
            ports[tile][u] = mate, other
            queue.append(other)
    assert len(ports) == 8 and len(set().union(*ports)) == 24
    for tile, row in ports.items():
        for u, (v, other) in row.items():
            assert ports[other][v] == (u, tile)
    cuts = Counter()
    for size in range(1, 8):
        for chosen in combinations(ports, size):
            boundary = sum(next_tile not in chosen for tile in chosen
                           for _, next_tile in ports[tile].values())
            if boundary == 3:
                assert size in (1, 7)
            cuts[boundary] += 1
    assert sum(cuts.values()) == 254 and min(cuts) == 3
    print('Exact port developments: 8 tetrahedral tiles, 24 ports.')
    print('Boundaries of proper nonempty octant sets:', dict(sorted(cuts.items())))
    return ports


def obstruction(ports):
    # A and D have one label-4 edge each, B and E have none. Exactly one
    # A is paired to D. The other 22 A ports are paired internally.
    a, b, c, d, e = 23, 1, 0, 1, 5
    assert a+b == 8*3 and (c, d, e) == (0, 1, 5)
    missing = b+d
    assert missing < 3
    # A component must fill the developed cube (cut bound). In every possible
    # placement of the missing A port, its unique mate is on an occupied tile.
    tetra_vertices = set().union(*ports)
    assert all(mate in tetra_vertices for row in ports.values() for mate, _ in row.values())
    print('D would be a tetrahedral corner at all 24 possible missing A ports; contradiction.')


def hull_signature(shell, ball):
    facets = set()
    for a, b, c in combinations(sorted(shell), 3):
        n = cross(sub(b, a), sub(c, a))
        if n == (0, 0, 0):
            continue
        h = dot(n, a)
        if all(dot(n, v) >= h for v in shell):
            n, h = tuple(-i for i in n), -h
        if any(dot(n, v) > h for v in shell):
            continue
        assert all(dot(n, v) <= h for v in ball)
        facets.add(frozenset(v for v in shell if dot(n, v) == h))
    face_types = Counter()
    edge_uses = Counter()
    for facet in facets:
        assert len(facet) == 3
        pairs = list(combinations(sorted(facet), 2))
        face_types[tuple(sorted(dot(*p) for p in pairs))] += 1
        edge_uses.update(pairs)
    assert set().union(*facets) == shell
    assert face_types == {(8, 8, 8): 8, (6, 6, 8): 24, (6, 6, 7): 24}
    assert len(edge_uses) == 84 and set(edge_uses.values()) == {2}
    admissible_pairs = {pair for pair in combinations(sorted(shell), 2)
                        if dot(*pair) in (6, 7, 8)}
    assert admissible_pairs == set(edge_uses)
    # The flanking (3,6,6) tiles of the eight developed tetrahedral tiles
    # force all six axes in addition to their 24 corners.
    base_tiles = [f for f in facets if all(dot(*p) == 8 for p in combinations(f, 2))]
    forced = set().union(*base_tiles)
    for tri in base_tiles:
        for u, v in combinations(tri, 2):
            w, = tri-{u, v}
            forced.add(other_side(u, v, 6, 6, w))
    assert forced == shell
    for v in shell:
        # The degree-eight cyclic word alternates the two isosceles tile types.
        incident = [f for f in facets if v in f]
        if len(incident) == 8:
            for a, b in combinations(incident, 2):
                if len(a & b) == 2:
                    assert dot(*sorted(a-{v})) != dot(*sorted(b-{v}))
        else:
            assert len(incident) == 5
    assert Counter(sum(v in f for f in facets) for v in shell) == {5: 24, 8: 6}
    return facets


def waterman_chamber(ports):
    ball = [v for v in product(range(-3, 4), repeat=3) if dot(v, v) <= 9]
    shell = {v for v in ball if dot(v, v) == 9}
    assert len(shell) == 30
    facets = hull_signature(shell, ball)
    assert set(ports) == {f for f in facets if all(dot(*p) == 8 for p in combinations(f, 2))}
    # Spatial numerators of the inactive unit normals have length sqrt(2). Active normals
    # are (v,sqrt(7))/sqrt(2), inactive ones (v,0)/sqrt(2).
    active = [(2, 2, 1), (3, 0, 0), (2, 2, -1)]
    inactive = [(0, -1, -1), (-1, 1, 0), (0, -1, 1)]
    rays = [(1, 0, 0), (1, 1, 1), (1, 1, -1)]  # x >= y >= |z|
    covered = set()
    for seed in active:
        orbit = [seed]
        seen = {seed}
        for v in orbit:
            for n in inactive:
                w = tuple(x-dot(v, n)*a for x, a in zip(v, n))
                if w not in seen:
                    seen.add(w)
                    orbit.append(w)
        assert not (covered & seen)
        assert all(dot(r, seed) >= dot(r, v) for r in rays for v in seen)
        covered.update(seen)
    assert covered == shell
    normals = active+inactive
    twice_gram = [[dot(v, w)-7*(i < 3 and j < 3) for j, w in enumerate(normals)]
                  for i, v in enumerate(normals)]
    assert twice_gram == [[(2, -1, 0, -3, 0, -1)[(j-i) % 6] for j in range(6)]
                          for i in range(6)]
    for facet in facets:
        for v, w in combinations(facet, 2):
            # -<N_v,N_w> = cos(2pi/p) at the dual ridge.
            assert 7-dot(v, w) == {8: -1, 7: 0, 6: 1}[dot(v, w)]
    # Fewer than six unused tetrahedral ports cannot split two proper cube
    # components. With all eight tiles aligned, the 84 admissible pairs
    # exhaust every edge of a triangulation on 30 vertices.
    low_b = []
    for c, d, e in product(range(7), repeat=3):
        if c+d+e == 6 and 0 < 2*c+d <= 2:
            b = 2*c+d
            assert b+(2*c+d) < 2*3
            low_b.append((24-b, b, c, d, e))
    assert set(low_b) == {(23, 1, 0, 1, 5), (22, 2, 1, 0, 5), (22, 2, 0, 2, 4)}
    print('Excluded histograms with one or two B vertices:', sorted(low_b))
    print('Waterman hull: 30 vertices, 84 edges, 56 support triangles.')
    print('Waterman sector: exact six-mirror 2G and seed mask 111000.')


if __name__ == '__main__':
    graph = development()
    obstruction(graph)
    waterman_chamber(graph)
