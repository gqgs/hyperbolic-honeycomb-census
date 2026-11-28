"""Independent three-solid certificate in each solid's circumcenter frame."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product

from audit_geometry import cross, dot, sub


def hull(sites):
    facets = set()
    for a, b, c in combinations(sites, 3):
        normal = cross(sub(b, a), sub(c, a))
        if not any(normal):
            continue
        h = dot(normal, a)
        distances = [dot(normal, x) - h for x in sites]
        if min(distances) < 0 < max(distances):
            continue
        assert h and all(d * h <= 0 for d in distances)
        facets.add(frozenset(v for v, d in zip(sites, distances) if d == 0))
    return facets


def symmetries(sites):
    result = []
    for p in permutations(range(3)):
        for signs in product((-1, 1), repeat=3):
            image = {x: tuple(signs[i] * x[p[i]] for i in range(3)) for x in sites}
            if set(image.values()) == set(sites):
                result.append(image)
    return result


def certify(sites, e2, tau, expected_faces, metric, group_order):
    sites = sorted(sites)
    scale2 = F(14, e2)
    assert all(tau * tau == 1 + scale2 * dot(x, x) for x in sites)
    facets = hull(sites)
    assert Counter(map(len, facets)) == expected_faces
    facet_use = Counter(pair for f in facets for pair in combinations(sorted(f), 2))
    edges = {pair for pair, count in facet_use.items() if count == 2}
    assert all(n in (1, 2) for n in facet_use.values())
    assert edges == {
        (a, b) for a, b in combinations(sites, 2) if dot(sub(a, b), sub(a, b)) == e2
    }
    group = symmetries(sites)
    assert len(group) == group_order and {g[sites[0]] for g in group} == set(sites)
    for a, b in edges:
        delta = sub(b, a)
        reflected = {
            x: tuple(t - F(2 * dot(x, delta), e2) * v for t, v in zip(x, delta))
            for x in sites
        }
        assert set(reflected.values()) == set(sites) and reflected[a] == b
        assert all({reflected[x] for x in f} == f for f in facets if {a, b} <= f)
    # Convex supporting polygons are cyclic (sphere intersected with plane).
    # Check their short equal chords form a single cycle on every face.
    for f in facets:
        adj = {x: {y for y in f if tuple(sorted((x, y))) in edges} for x in f}
        assert all(len(v) == 2 for v in adj.values())
        reached = {next(iter(f))}
        for _ in f:
            reached |= set.union(*(adj[x] for x in reached))
        assert reached == f

    def product_at_site(b, c):
        C = 1 + scale2 * dot(sub(b, c), sub(b, c)) / 2
        return (64 - C) / 7

    flags = {}
    for a in sites:
        ns = [b for b in sites if tuple(sorted((a, b))) in edges]
        assert len(ns) == 3
        for b, c, d in permutations(ns):
            tag = tuple(product_at_site(x, y) for x, y in combinations((b, c, d), 2))
            assert sorted(tag) == sorted(metric)
            flags[a, b, c, d] = tag
    for flag, tag in flags.items():
        orbit = {tuple(g[x] for x in flag) for g in group}
        assert orbit == {f for f, t in flags.items() if t == tag}
    # A flag tetrahedron has unique rank centers. The face centroid,
    # edge midpoint and origin lie in the relative interiors in the Klein frame.
    assert all(sum(x[i] for x in sites) == 0 for i in range(3))
    print(
        len(sites),
        "sites;",
        len(edges),
        "edges;",
        dict(expected_faces),
        "supporting faces;",
        len(flags),
        "flags; metric",
        metric,
        "; symmetry order",
        len(group),
    )


if __name__ == "__main__":
    tetra = {x for x in product((-1, 1), repeat=3) if x[0] * x[1] * x[2] == 1}
    truncated = {
        tuple(2 * x + y for x, y in zip(a, b)) for a, b in permutations(tetra, 2)
    }
    octa = {
        p for i, j in product((-1, 1), repeat=2) for p in permutations((0, i, 2 * j))
    }
    certify(tetra, 8, F(5, 2), {3: 4}, (8, 8, 8), 24)
    certify(truncated, 8, F(9, 2), {3: 4, 6: 4}, (8, 6, 6), 24)
    certify(octa, 2, F(6), {4: 6, 6: 8}, (7, 6, 6), 48)
