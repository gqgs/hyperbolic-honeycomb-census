"""Independent spherical exhaustion by completing whole cyclic vertex stars."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations
from math import isqrt

from audit_geometry import CAPS, coordinates, cross, dot, faces

SHAPES = ((8, 8, 8), (6, 6, 8), (6, 6, 7))
LIMIT = (8, 24, 24)
WEDGES = {
    g: sorted({(h, k) for shape in SHAPES for x, h, k in permutations(shape) if g == x})
    for g in (6, 7, 8)
}


@lru_cache(None)
def third(v, a, h, k):
    g = dot(v, a)
    d2 = 729 + 2 * g * h * k - 9 * (g * g + h * h + k * k)
    assert int(d2) == d2
    det = isqrt(int(d2))
    assert det * det == d2
    n = cross(v, a)
    return tuple(
        F((9 * h - g * k) * x + (9 * k - g * h) * y + det * z, 81 - g * g)
        for x, y, z in zip(v, a, n)
    )


def cycle_triangle(v, a, b):
    return min((v, a, b), (a, b, v), (b, v, a))


@lru_cache(None)
def words(g):
    frames = {
        6: ((-3, 0, 0), (-2, -2, -1)),
        7: ((-2, -2, -1), (-2, -2, 1)),
        8: ((-2, -2, -1), (-2, -1, -2)),
    }
    v, a = frames[g]
    assert dot(v, a) == g and dot(v, v) == dot(a, a) == 9
    normal = cross(v, a)
    result = []

    def side(x):
        y = dot(normal, x)
        return y < 0 or (y == 0 and 9 * dot(a, x) - g * dot(v, x) < 0)

    def visit(current, word):
        for h, k in WEDGES[dot(v, current)]:
            q = third(v, current, h, k)
            if dot(normal, q) == 0 and 9 * dot(a, q) - g * dot(v, q) > 0:
                if q == a:
                    result.append((*word, (h, k)))
                continue
            if side(current) and not side(q):
                continue
            visit(q, (*word, (h, k)))

    visit(a, ())
    return result


@lru_cache(None)
def complete_stars(v, a, b):
    result = []
    for word in words(dot(v, a)):
        if word[0] != (dot(v, b), dot(a, b)):
            continue
        previous = a
        Fset = []
        for h, k in word:
            following = third(v, previous, h, k)
            Fset.append(cycle_triangle(v, previous, following))
            previous = following
        assert previous == a
        result.append(frozenset(Fset))
    return result


@lru_cache(None)
def metric(face):
    return SHAPES.index(tuple(sorted(dot(a, b) for a, b in combinations(face, 2))))


@lru_cache(None)
def too_close(a, b):
    # Minimum altitude to any opposite side has sin^2=25/153.
    # A different vertex must either be a neighbor or outside this open star disk.
    g = dot(a, b)
    return g > 0 and 17 * g * g > 1152


def signature(triangles):
    pts = set().union(*map(set, triangles))

    # Dot triples with a basis describe the entire embedded incidence geometry.
    def key(anchor):
        proj = {v: tuple(dot(v, a) for a in anchor) for v in pts}
        return tuple(sorted(tuple(sorted(proj[v] for v in tri)) for tri in triangles))

    anchors = (a for tri in triangles if metric(tri) == 0 for a in permutations(tri))
    return min(map(key, anchors))


def enumerate_links():
    seed = ((-2, -2, -1), (-2, -2, 1), (-3, 0, 0))
    a, b, c = seed
    assert (dot(a, b), dot(a, c), dot(b, c)) == (7, 6, 6) and dot(cross(a, b), c) > 0
    outputs = set()
    states = 0

    def walk(patch, done):
        nonlocal states
        states += 1
        incidence = defaultdict(set)
        edges = {}
        for t in patch:
            for i in range(3):
                u, v, w = t[i], t[(i + 1) % 3], t[(i + 2) % 3]
                incidence[u].add(t)
                old = edges.setdefault((u, v), w)
                if old != w:
                    return
        vertices = set(incidence)
        if vertices == done:
            if len(vertices) == 30 and len(patch) == 56:
                assert all((v, u) in edges for u, v in edges)
                outputs.add(patch)
            return
        best = None
        for v in sorted(vertices - done):
            tri = min(incidence[v])
            i = tri.index(v)
            a, b = tri[(i + 1) % 3], tri[(i + 2) % 3]
            choices = []
            for fan in complete_stars(v, a, b):
                if not incidence[v] <= fan:
                    continue
                added = fan - patch
                if any(done.intersection(t) for t in added):
                    continue
                new = patch | added
                if any(n > LIMIT[t] for t, n in Counter(map(metric, new)).items()):
                    continue
                extra = set().union(*map(set, fan)) - vertices
                if len(vertices) + len(extra) > 30:
                    continue
                if any(too_close(w, u) for w in extra for u in vertices) or any(
                    too_close(w, u) for w, u in combinations(extra, 2)
                ):
                    continue
                choices.append(new)
            if not choices:
                return
            if best is None or len(choices) < len(best[1]):
                best = v, choices
                if len(choices) == 1:
                    break
        v, options = best
        for new in options:
            walk(new, done | {v})

    walk(frozenset((cycle_triangle(*seed),)), set())
    classes = Counter(signature(f) for f in outputs)
    return states, len(outputs), classes


if __name__ == "__main__":
    n, anchored, classes = enumerate_links()
    print(
        "Star search:",
        n,
        "states,",
        anchored,
        "framed outputs,",
        len(classes),
        "classes",
        flush=True,
    )
    examples = ((), CAPS[:1], CAPS[:2], (CAPS[0], (1, 1, 1)), CAPS, (*CAPS, (1, 1, -1)))
    observed = []
    for caps in examples:
        pts = coordinates(caps)
        fs = [tuple(tuple(F(x, 3) for x in pts[i]) for i in t) for t in faces(pts)]
        observed.append(classes.pop(signature(fs)))
    assert not classes
    print("Framed counts by cap pattern:", observed)
