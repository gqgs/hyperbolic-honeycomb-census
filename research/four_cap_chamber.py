"""A compact Coxeter realization for the four-cap link at cosh(edge)=8."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import prod

from cyclic_hull_audit import hull_graph, orbit, verify_cell
from octant_regluings import OCTANTS, patches, reglue, regluings
from waterman_link_certificate import cross, dot, sub

# Normals have spatial part N[i]/sqrt(2) and time sqrt(7/2) or zero.
N = ((F(7, 3), F(4, 3), F(4, 3)), (3, 0, 0), (2, 2, -1),
     (0, -1, -1), (-1, 1, 0), (0, -1, 1))
ACTIVE = (1, 1, 1, 0, 0, 0)
O = (F(0), F(0), F(0), F(1))


def short_edge_mirrors(faces):
    vertices = set().union(*faces)
    normals = set()
    for f in faces:
        for a, b in combinations(f, 2):
            if dot(a, b) == 8:
                n = sub(a, b)
                normals.add(min(n, tuple(-x for x in n)))
    assert len(normals) == 6
    return sum({tuple(x-dot(v, n)*z for x, z in zip(v, n)) for v in vertices}
               == vertices for n in normals)


def sector(vertices):
    rays = ((1, 0, 0), (1, 1, 1), (1, 1, -1))
    shell = set()
    for rep in N[:3]:
        seen = orbit(rep, N[3:], lambda v, n: tuple(x-dot(v, n)*y for x, y in zip(v, n)))
        assert not shell & seen
        assert all(dot(p, rep) >= dot(p, v) for p in rays for v in seen)
        shell.update(seen)
    assert shell == vertices
    gram = [[dot(u, v)-7*a*b for u, a in zip(N, ACTIVE)] for v, b in zip(N, ACTIVE)]
    assert gram == [
        [2, 0, -1, -F(8, 3), -1, 0], [0, 2, -1, 0, -3, 0],
        [-1, -1, 2, -1, 0, -3], [-F(8, 3), 0, -1, 2, -1, 0],
        [-1, -3, 0, -1, 2, -1], [0, 0, -3, 0, -1, 2],
    ]
    # In Klein coordinates sqrt(7)*r, the six inequalities are n.r <= a.
    corners = {}
    for ids in combinations(range(6), 3):
        u, v, w = (N[i] for i in ids)
        dual = (cross(v, w), cross(w, u), cross(u, v))
        det = dot(u, dual[0])
        if not det:
            continue
        r = tuple(F(sum(ACTIVE[i]*z[j] for i, z in zip(ids, dual)), det) for j in range(3))
        gaps = tuple(a-dot(n, r) for n, a in zip(N, ACTIVE))
        if min(gaps) < 0:
            continue
        assert tuple(i for i, gap in enumerate(gaps) if gap == 0) == ids
        assert 7*dot(r, r) < 1
        corners[ids] = r
    assert len(corners) == 8
    assert all(sum(i in ids for ids in corners) == 4 for i in range(6))
    return corners


def reflect(site, i):
    # Lorentz coordinates are (sqrt(7)*y, t). Both stored parts stay rational.
    y, t = site[:3], site[3]
    k = dot(y, N[i])-ACTIVE[i]*t
    return (*tuple(x-k*n for x, n in zip(y, N[i])), t-7*k*ACTIVE[i])


@lru_cache(maxsize=None)
def distance_cos(u, v):
    return u[3]*v[3]-7*dot(u[:3], v[:3])


def certify_cells(corners, link):
    cell_faces = {}
    expected = {4: ((3, 4),), 12: ((3, 4), (6, 4)), 24: ((4, 6), (6, 8))}
    base_counts = Counter()
    for ids, r in corners.items():
        cell = frozenset(orbit(O, ids, reflect))
        assert all(distance_cos(u, u) == 1 and u[3]-7*dot(u[:3], r) == 1 for u in cell)
        graph = hull_graph(cell)
        if graph is None:
            continue
        signature = verify_cell(cell, graph, distance_cos, F(8))
        assert signature == expected[len(cell)]
        base_counts[len(cell)] += 1
        _, edges = graph
        neighbors = frozenset(u for edge in edges if O in edge for u in edge if u != O)
        assert len(neighbors) == 3 and all(u[3] == 8 for u in neighbors)
        # The two transported sets retain their correspondence within a pair.
        def reflect_pair(pair, i):
            return tuple(frozenset(reflect(u, i) for u in subset) for subset in pair)
        for other, directions in orbit((cell, neighbors), (3, 4, 5), reflect_pair):
            face = frozenset(u[:3] for u in directions)
            assert cell_faces.setdefault(other, face) == face
    counts = Counter(map(len, cell_faces))
    assert counts == {4: 8, 12: 24, 24: 24}
    assert len(cell_faces) == len(link) and set(cell_faces.values()) == link
    print('Base three-cells (by number of vertices):', dict(sorted(base_counts.items())))
    print('Full seeded star:', dict(sorted(counts.items())), 'and the exact four-cap link.')


def main():
    for hist, (faces, _) in sorted(regluings().items(), reverse=True):
        print(hist, 'short-edge mirrors preserving the link:', short_edge_mirrors(faces), '/ 6')
    faces, caps = patches()
    link = reglue(faces, caps, [s for s in OCTANTS if prod(s) == 1])
    corners = sector(set().union(*link))
    print('Eight material corners; largest squared Klein radius:', max(7*dot(r, r) for r in corners.values()))
    certify_cells(corners, link)


if __name__ == '__main__':
    main()
