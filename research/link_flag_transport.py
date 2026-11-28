"""Flags of a fixed-metric spherical link and all colored edge identifications."""
from collections import defaultdict
from itertools import combinations, permutations

from waterman_link_certificate import dot


def symmetries(faces, vertices):
    """An ordered tetrahedral tile is a basis with a fixed Gram matrix."""
    tiles = [tuple(sorted(f)) for f in faces if all(dot(a, b) == 8 for a, b in combinations(f, 2))]
    root = min(tiles)
    projections = [tuple(dot(v, a) for a in root) for v in vertices]
    group = []
    for tile in tiles:
        for frame in permutations(tile):
            lookup = {tuple(dot(v, a) for a in frame): i for i, v in enumerate(vertices)}
            if not all(p in lookup for p in projections):
                continue
            g = tuple(lookup[p] for p in projections)
            change = dict(zip(vertices, (vertices[i] for i in g)))
            assert {frozenset(change[v] for v in f) for f in faces} == faces
            group.append(g)
    return sorted(group)


class Flags:
    """(u,v,w) selects the honeycomb edge u, face uv, and cell uvw at the site."""

    def __init__(self, faces):
        self.verts = sorted(set().union(*faces))
        self.group = symmetries(faces, self.verts)
        index = {v: i for i, v in enumerate(self.verts)}
        self.ff = sorted(tuple(index[x] for x in f) for tri in faces for f in permutations(tri))
        self.index = {f: i for i, f in enumerate(self.ff)}
        assert len(self.index) == len(self.ff) == 336
        across = defaultdict(list)
        self.by_edge = defaultdict(list)
        for i, (u, v, w) in enumerate(self.ff):
            across[u, v].append(w)
            self.by_edge[u].append(i)
        self.s1, self.s2, self.s3, self.p, self.cell = [], [], [], [], []
        for u, v, w in self.ff:
            w1, w2 = across[u, v]
            self.s1.append(self.index[v, u, w])
            self.s2.append(self.index[u, w, v])
            self.s3.append(self.index[u, v, w2 if w == w1 else w1])
            products = (dot(self.verts[a], self.verts[b]) for a, b in combinations((u,v,w), 2))
            self.cell.append(tuple(sorted(products)))
            self.p.append({6: 6, 7: 4, 8: 3}[dot(self.verts[u], self.verts[v])])

        self.orbits = {}
        self.reps = []
        for i, flag in enumerate(self.ff):
            if i in self.orbits:
                continue
            orbit = {self.index[tuple(g[v] for v in flag)] for g in self.group}
            assert len(orbit) == len(self.group) and orbit.isdisjoint(self.orbits)
            self.orbits.update(dict.fromkeys(orbit, len(self.reps)))
            self.reps.append(i)
        self.matches = {(u, v): self.charts(u, v) for u in self.by_edge for v in self.by_edge}

    def charts(self, u, v):
        """Enumerate labeled dihedral maps between the two actual edge fans."""
        source = self.by_edge[u]
        target = self.by_edge[v]
        result = []
        if len(source) != len(target):
            return result
        for image in target:
            todo = [(source[0], image)]
            chart = {}
            for x, y in todo:
                if x in chart:
                    if chart[x] != y:
                        break
                    continue
                if self.p[x] != self.p[y] or self.cell[x] != self.cell[y]:
                    break
                chart[x] = y
                todo.extend(((self.s2[x], self.s2[y]), (self.s3[x], self.s3[y])))
            else:
                if len(chart) == len(set(chart.values())) == len(target):
                    result.append(chart)
        return result
