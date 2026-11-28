"""Exact facet pairings, ridge words and corner stars for five compact polars."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations

from cyclic_hull_audit import hull_graph, verify_cell
from link_flag_transport import Flags
from octant_regluings import regluings
from waterman_link_certificate import cross, dot, sub

I = tuple(tuple(int(i == j) for j in range(4)) for i in range(4))
O = (0, 0, 0, 1)
J = (7, 7, 7, -1)
# Transpositions of the endpoint-changing involution on full-symmetry flag
# orbits. The flag order is fixed by lexicographic coordinates, then triples.
PAIRINGS = {
    (24,0,0,0,6): (),
    (21,3,0,3,3): ((18,27),(19,26),(20,25),(21,24),(22,23),(28,36),(29,37),
                     (30,31),(32,35),(33,34),(43,49),(44,50),(45,48),(46,47)),
    (18,6,1,4,1): ((8,18),(9,19),(10,15),(11,14),(12,17),(13,16),(20,25),(21,24),
                     (22,28),(23,29),(26,27),(35,41),(36,42),(37,38),(39,45),(40,46),
                     (43,48),(44,47),(60,69),(61,68),(62,67),(63,66),(64,65),
                     (70,79),(71,78),(72,77),(73,76),(74,75)),
    (15,9,3,3,0): ((0,1),(2,4),(3,5),(22,32),(23,33),(24,29),(25,28),
                     (26,31),(27,30),(34,54),(35,55),(36,53),(37,52),(38,51)),
    (12,12,6,0,0): (),
}


@lru_cache(maxsize=30000)
def multiply(a, b):
    columns = tuple(zip(*b))
    return tuple(tuple(sum(x*y for x,y in zip(row,col) if x and y) for col in columns)
                 for row in a)


def apply(matrix, v):
    return tuple(sum(x*y for x,y in zip(row,v) if x and y) for row in matrix)


def lift(rotation):
    return tuple(tuple(row) + (0,) for row in rotation) + ((0,0,0,1),)


def inverse_lorentz(g):
    return tuple(tuple(F(g[j][i]*J[j], J[i]) for j in range(4)) for i in range(4))


def frame(source, target):
    a, b, c = source
    dual = (cross(b,c), cross(c,a), cross(a,b))
    det = dot(a, dual[0])
    return tuple(tuple(F(sum(target[k][i]*dual[k][j] for k in range(3)), det)
                       for j in range(3)) for i in range(3))


def reflection(v):
    return tuple(tuple(int(i == j)-v[i]*v[j] for j in range(3)) + (v[i],)
                 for i in range(3)) + (tuple(-7*x for x in v) + (8,),)


def site(g):
    return tuple(row[3] for row in g)


def reflected_sites(directions):
    found = {O}
    todo = [O]
    for v in todo:
        for mirror in directions:
            w = apply(mirror, v)
            if w not in found:
                found.add(w)
                todo.append(w)
                assert len(found) <= 24
    return found


def chart_at(fl, u, involution):
    vertices = fl.verts
    for v in range(len(vertices)):
        for chart in fl.matches[u,v]:
            if not all(involution[fl.orbits[x]] == fl.orbits[y] for x,y in chart.items()):
                continue
            f = fl.by_edge[u][0]
            source = tuple(vertices[i] for i in fl.ff[f])
            target = tuple(vertices[i] for i in fl.ff[chart[f]])
            D = frame(source, target)
            R = tuple(zip(*D))
            assert multiply(D, R) == tuple(row[:3] for row in I[:3])
            change = {i:j for x,y in chart.items() for i,j in zip(fl.ff[x], fl.ff[y])}
            assert all(apply(D, vertices[i]) == vertices[j]
                       for x,y in chart.items() for i,j in zip(fl.ff[x], fl.ff[y]))
            motion = multiply(reflection(vertices[u]), lift(R))
            assert multiply(inverse_lorentz(motion), motion) == I
            assert site(motion) == (*vertices[u], 8)
            return motion, change
    raise AssertionError(('No physical lift at facet', u))


def verify(hist, faces, *, transpositions=None, flags=None):
    fl = Flags(faces) if flags is None else flags
    vertices = fl.verts
    anchor = fl.ff[0]
    src = tuple(vertices[i] for i in anchor)
    group = {lift(frame(src, tuple(vertices[k[i]] for i in anchor))): k for k in fl.group}
    involution = list(range(len(fl.reps)))
    if transpositions is None:
        transpositions = PAIRINGS[hist]
    for i,j in transpositions:
        assert involution[i] == i and involution[j] == j
        involution[i], involution[j] = j, i
    charts = [chart_at(fl, u, involution) for u in range(len(vertices))]
    actions, changes = zip(*charts)
    inverses = tuple(map(inverse_lorentz, actions))
    for u, motion in enumerate(actions):
        assert multiply(motion, actions[changes[u][u]]) in group
        for k, permutation in group.items():
            assert multiply(inverses[permutation[u]], multiply(k, motion)) in group

    for u,b in {(u,b) for u,b,w in fl.ff}:
        p = {6:6, 7:4, 8:3}[dot(vertices[u], vertices[b])]
        g, a, c = I, u, b
        for step in range(1, p+1):
            g = multiply(g, actions[a])
            a, c = changes[a][c], changes[a][a]
            if step < p:
                assert g not in group
        assert g in group and group[g][a] == u and group[g][c] == b

    counts = Counter()
    models = {}
    for tri in sorted({tuple(sorted(f)) for f in fl.ff}):
        a,b,c = (vertices[i] for i in tri)
        n = cross(sub(b,a), sub(c,a))
        h = dot(a,n)
        assert 7*dot(n,n) < h*h
        if h < 0:
            n, h = tuple(-x for x in n), -h
        assert {i for i,x in enumerate(vertices) if dot(n,x) == h} == set(tri)
        assert all(dot(n,x) <= h for x in vertices)
        expected = reflected_sites(tuple(reflection(x) for x in (a,b,c)))
        tiles = {O:(I,tri)}
        todo = [O]
        for x in todo:
            g, corners = tiles[x]
            for i in corners:
                ng = multiply(g, actions[i])
                y = site(ng)
                assert y in expected
                nt = tuple(sorted(changes[i][j] for j in corners))
                if y in tiles:
                    old, old_tri = tiles[y]
                    diff = multiply(inverse_lorentz(old), ng)
                    assert diff in group
                    assert tuple(sorted(group[diff][j] for j in nt)) == old_tri
                else:
                    tiles[y] = ng, nt
                    todo.append(y)
        assert tiles.keys() == expected
        assert {y[:3] for y in expected if y[3] == 8} == {a,b,c}
        assert all(y[3]**2-7*dot(y[:3],y[:3]) == 1 and
                   h*(y[3]-1) == 7*dot(n,y[:3]) for y in expected)
        size = len(expected)
        counts[size] += 1
        models.setdefault(size, expected)
        assert sorted((dot(a,b),dot(a,c),dot(b,c))) == {4:[8,8,8],12:[6,6,8],24:[6,6,7]}[size]
    assert counts == {4:8, 12:24, 24:24}
    return counts, models, len(group)


def main():
    links = regluings()
    classes = {4:((3,4),), 12:((3,4),(6,4)), 24:((4,6),(6,8))}
    for hist in PAIRINGS:
        counts, models, order = verify(hist, links[hist][0])
        # Equal ordered Gram data conjugate the three generating mirrors.
        # One model per size suffices; run it again for every realized link.
        def distance(u,v):
            return u[3]*v[3]-7*dot(u[:3], v[:3])
        for size, cell in models.items():
            assert verify_cell(cell, hull_graph(cell), distance, F(8)) == classes[size]
        print(hist, 'stabilizer', order, 'corner stars', dict(sorted(counts.items())))


if __name__ == '__main__':
    main()
