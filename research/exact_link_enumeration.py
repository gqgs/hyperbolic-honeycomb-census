"""Enumerate round links at cosh(edge)=8 with 8 T, 24 U and 24 V triangles.

Standard library only. Use --reverse for a second boundary traversal. All
points use homogeneous integer coordinates (x,y,z,d) for (x,y,z)/d, d>0.
"""
import argparse
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations
from math import gcd, lcm

from octant_regluings import FANS, WEDGES, regluings
from waterman_link_certificate import cross, dot

SHAPES = ((8, 8, 8), (6, 6, 8), (6, 6, 7))  # scalar products on the edges
INVENTORY = (8, 24, 24)
ROOT = ((1, 2, 2, 1), (2, 1, 2, 1), (2, 2, 1, 1))
DETERMINANTS = (5, 9, 12)  # positive oriented volumes of T, U and V


def possible_triangles():
    """List all oriented assignments of the two remaining edge products."""
    options = {6: [], 7: [], 8: []}
    for shape, sides in enumerate(SHAPES):
        for g, h, k in sorted(set(permutations(sides))):
            # det(Gram) = det(a,b,c)^2. This sign also certifies strict
            # support at every possible adjacent pair (see the proof).
            assert 729+2*g*h*k-9*(g*g+h*h+k*k) == DETERMINANTS[shape]**2
            assert 9+g-h-k > 0
            options[g].append((shape, h, k))
    return options


OPTIONS = possible_triangles()


def normalized(x, y, z, denominator):
    assert denominator > 0
    common = gcd(gcd(x, y), gcd(z, denominator))
    return x//common, y//common, z//common, denominator//common


def spatial_dot(a, b):
    return a[0]*b[0] + a[1]*b[1] + a[2]*b[2]


@lru_cache(maxsize=None)
def third_vertex(a, b, g, h, k, shape):
    """The unique point c on the left of ab with a.c=h, b.c=k."""
    weight_a = (9*h-g*k)*b[3]
    weight_b = (9*k-g*h)*a[3]
    normal = cross(a[:3], b[:3])
    numerators = [weight_a*a[i] + weight_b*b[i] + DETERMINANTS[shape]*normal[i]
                  for i in range(3)]
    c = normalized(*numerators, (81-g*g)*a[3]*b[3])
    assert spatial_dot(a, b) == g*a[3]*b[3]
    assert spatial_dot(a, c) == h*a[3]*c[3] and spatial_dot(b, c) == k*b[3]*c[3]
    assert spatial_dot(c, c) == 9*c[3]**2
    return c


@lru_cache(maxsize=None)
def support_plane(a, b, c):
    """Return (n,H) so all vertices on this face satisfy n.point=H>0."""
    u = tuple(b[i]*a[3]-a[i]*b[3] for i in range(3))
    v = tuple(c[i]*a[3]-a[i]*c[3] for i in range(3))
    n = cross(u, v)
    return normalized(*(x*a[3] for x in n), spatial_dot(n, a))


def strictly_below(plane, point):
    return spatial_dot(plane, point) < plane[3]*point[3]


@lru_cache(maxsize=None)
def wedge_indices(g, h, k):
    def wedge(first, second, opposite):
        return WEDGES.index((*sorted((first, second)), opposite))
    return wedge(g, h, k), wedge(g, k, h), wedge(h, k, g)


class Search:
    """Grow an oriented patch. A directed edge is occupied on its left."""

    def __init__(self, reverse=False):
        self.reverse = reverse
        self.halfedges = {}
        self.vertices = Counter()
        self.faces = []
        self.inventory = [0, 0, 0]
        self.solutions = {}
        self.states = 0
        self.add((*ROOT, 8, 8, 8, 0))

    def add(self, triangle):
        a, b, c, g, h, k, shape = triangle
        for u, v, metric in ((a, b, g), (b, c, k), (c, a, h)):
            assert (u, v) not in self.halfedges
            self.halfedges[u, v] = metric
        self.vertices.update((a, b, c))
        self.faces.append((support_plane(a, b, c), triangle))
        self.inventory[shape] += 1

    def remove_last(self):
        _, (a, b, c, g, h, k, shape) = self.faces.pop()
        for edge in ((a, b), (b, c), (c, a)):
            del self.halfedges[edge]
        for u in (a, b, c):
            self.vertices[u] -= 1
            if self.vertices[u] == 0:
                del self.vertices[u]
        self.inventory[shape] -= 1

    def candidates(self, a, b, g):
        result = []
        for shape, h, k in OPTIONS[g]:
            if self.inventory[shape] == INVENTORY[shape]:
                continue
            c = third_vertex(a, b, g, h, k, shape)
            if (b, c) in self.halfedges or (c, a) in self.halfedges:
                continue
            if c not in self.vertices:
                if len(self.vertices) == 30 or any(not strictly_below(n, c) for n, _ in self.faces):
                    continue
            plane = support_plane(a, b, c)
            if any(not strictly_below(plane, v) for v in self.vertices if v not in (a, b, c)):
                continue
            result.append((a, b, c, g, h, k, shape))
        return result

    def record(self):
        assert len(self.vertices) == 30 and tuple(self.inventory) == INVENTORY
        assert all((v, u) in self.halfedges for u, v in self.halfedges)
        stars = {v: [0]*5 for v in self.vertices}
        for _, (a, b, c, g, h, k, _) in self.faces:
            for v, i in zip((a, b, c), wedge_indices(g, h, k)):
                stars[v][i] += 1
        counts = Counter(tuple(star) for star in stars.values())
        assert set(counts) <= set(FANS)
        hist = tuple(counts[fan] for fan in FANS)
        signature = frozenset(tuple(sorted(tri[:3])) for _, tri in self.faces)
        assert signature not in self.solutions
        self.solutions[signature] = hist

    def walk(self):
        self.states += 1
        if len(self.faces) == 56:
            self.record()
            return
        best = None
        edges = self.halfedges.items()
        for (b, a), g in (reversed(edges) if self.reverse else edges):
            if (a, b) in self.halfedges:
                continue
            options = self.candidates(a, b, g)
            if not options:
                return
            if best is None or len(options) < len(best):
                best = options
                if len(best) == 1:
                    break
        if best is not None:
            for triangle in best:
                self.add(triangle)
                self.walk()
                self.remove_last()


def in_root_frame(v, anchor):
    # Rows of the fixed root are 2J-I (J all ones). Its inverse is 2J/5-I.
    products = [dot(v, w) for w in anchor]
    shift = Fraction(2*sum(products), 5)
    coords = [shift-x for x in products]
    den = lcm(*(x.denominator for x in coords))
    return normalized(*(int(x*den) for x in coords), den)


def constructed_signatures():
    signatures = {}
    for hist, (faces, _) in regluings().items():
        vertices = set().union(*faces)
        for f in faces:
            if not all(dot(a, b) == 8 for a, b in combinations(f, 2)):
                continue
            for anchor in permutations(f):
                points = {v: in_root_frame(v, anchor) for v in vertices}
                sig = frozenset(tuple(sorted(points[v] for v in face)) for face in faces)
                assert signatures.setdefault(sig, hist) == hist
    return signatures


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--reverse', action='store_true', help='reverse the boundary tie order')
    parser.add_argument('--histograms', action='store_true', help='report all 28 inventory decisions')
    args = parser.parse_args()
    search = Search(reverse=args.reverse)
    search.walk()
    assert search.solutions == constructed_signatures()
    counts = Counter(search.solutions.values())
    assert len(counts) == 6 and sum(counts.values()) == 35
    print(search.states, 'recursive states;', len(search.solutions), 'fixed-frame completions.')
    for hist, n in sorted(counts.items(), reverse=True):
        print(hist, n)
    print('All face sets agree exactly with the six cap-regluing representatives.')
    inventory = set()
    for c in range(7):
        for d in range(7-c):
            b = 2*c+d
            inventory.add((24-b, b, c, d, 6-c-d))
    assert len(inventory) == 28 and set(counts) <= inventory
    if args.histograms:
        for hist in sorted(inventory, reverse=True):
            print(hist, 'realized' if hist in counts else 'excluded')


if __name__ == '__main__':
    main()
