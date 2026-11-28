"""Independent geometric and SAT input for the fixed link census.

Coordinates use three times the radius-three vector, so all entries are integers.
No module from the earlier enumeration or its witness files is imported.
"""

from collections import defaultdict
from itertools import combinations, permutations, product

if not __debug__:
    raise RuntimeError("The exact audit requires Python assertions; run without -O.")

CAPS = ((-1, -1, -1), (-1, 1, 1), (1, -1, 1))
CAPSETS = (CAPS[:1], CAPS[:2], CAPS, (CAPS[0], (1, 1, 1)), (), (*CAPS, (1, 1, -1)))
EDGE = {72: 3, 63: 4, 54: 6}


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def cross(a, b):
    return (
        a[1] * b[2] - a[2] * b[1],
        a[2] * b[0] - a[0] * b[2],
        a[0] * b[1] - a[1] * b[0],
    )


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def coordinates(caps):
    pts = []
    for v in product(range(-3, 4), repeat=3):
        if dot(v, v) != 9:
            continue
        cut = [s for s in caps if dot(v, s) > 3]
        assert len(cut) <= 1
        if cut:
            (s,) = cut
            pts.append(tuple(2 * dot(v, s) * a - 3 * b for a, b in zip(s, v)))
        else:
            pts.append(tuple(3 * x for x in v))
    return sorted(pts)


def faces(pts):
    result = []
    for i, j, k in combinations(range(len(pts)), 3):
        n = cross(sub(pts[j], pts[i]), sub(pts[k], pts[i]))
        h = dot(n, pts[i])
        if h and all(
            (h - dot(n, v)) * h > 0 for t, v in enumerate(pts) if t not in (i, j, k)
        ):
            result.append((i, j, k))
    assert len(result) == 56
    return result


def compose(p, q):
    return tuple(p[i] for i in q)


def group3(pts):
    """Map a generic spanning triple by its complete Gram data."""
    i, j, k = next(
        t
        for t in combinations(range(len(pts)), 3)
        if dot(pts[t[0]], cross(pts[t[1]], pts[t[2]]))
    )
    inner = [[dot(a, b) for b in pts] for a in pts]
    ref = [tuple(inner[t][v] for t in (i, j, k)) for v in range(len(pts))]
    result = []
    for a, b, c in permutations(range(len(pts)), 3):
        if (inner[a][b], inner[a][c], inner[b][c]) != (
            inner[i][j],
            inner[i][k],
            inner[j][k],
        ):
            continue
        lookup = {tuple(inner[t][v] for t in (a, b, c)): v for v in range(len(pts))}
        if all(p in lookup for p in ref):
            result.append(tuple(lookup[p] for p in ref))
    return sorted(result)


def subgroups(group):
    identity = tuple(range(len(group[0])))
    pending = [frozenset((identity,))]
    seen = set(pending)
    for h in pending:
        for g in group:
            if g in h:
                continue
            gen = (*h, g)
            closure = {identity}
            todo = [identity]
            for a in todo:
                for b in gen:
                    c = compose(a, b)
                    if c not in closure:
                        closure.add(c)
                        todo.append(c)
            new = frozenset(closure)
            if new not in seen:
                seen.add(new)
                pending.append(new)
    return sorted(seen, key=lambda h: (-len(h), sorted(h)))


class Geometry:
    def __init__(self, caps):
        self.pts = p = coordinates(caps)
        fs = faces(p)
        self.flags = f = sorted(t for tri in fs for t in permutations(tri))
        assert len(f) == 336 and len(set(p)) == 30
        self.index = idx = {t: i for i, t in enumerate(f)}
        self.group = group3(p)
        self.action = {g: [idx[tuple(g[i] for i in t)] for t in f] for g in self.group}
        around = defaultdict(list)
        self.at = defaultdict(list)
        for i, (a, b, c) in enumerate(f):
            around[a, b].append(c)
            self.at[a].append(i)
        self.s1 = [idx[b, a, c] for a, b, c in f]
        self.s2 = [idx[a, c, b] for a, b, c in f]
        self.s3 = [idx[a, b, next(d for d in around[a, b] if d != c)] for a, b, c in f]
        self.orders = [EDGE[dot(p[a], p[b])] for a, b, c in f]
        self.metric = [tuple(dot(p[a], p[b]) for a, b in combinations(t, 2)) for t in f]
        labels = {t: i for i, t in enumerate(sorted(set(self.metric)))}
        self.tags = [labels[t] for t in self.metric]
        assert len(labels) == 7
        # Rigid transports of a complete marked facet neighborhood, using only
        # scalar products and a signed determinant. The third row fixes chirality.
        self.charts = []
        for a, flags in sorted(self.at.items()):
            neighbors = sorted({f[x][1] for x in flags})
            b = neighbors[0]
            length = dot(p[a], p[b])
            normal = cross(p[a], p[b])
            domain = [a, *neighbors]
            for c, targets in sorted(self.at.items()):
                dst = sorted({f[y][1] for y in targets})
                if len(dst) != len(neighbors):
                    continue
                for d in dst:
                    if dot(p[c], p[d]) != length:
                        continue
                    n = cross(p[c], p[d])
                    lookup = {
                        (dot(p[c], p[t]), dot(p[d], p[t]), dot(n, p[t])): t
                        for t in [c, *dst]
                    }
                    for sign in (-1, 1):
                        keys = [
                            (dot(p[a], p[t]), dot(p[b], p[t]), sign * dot(normal, p[t]))
                            for t in domain
                        ]
                        if not all(k in lookup for k in keys):
                            continue
                        remap = dict(zip(domain, (lookup[k] for k in keys)))
                        triples = [tuple(remap[v] for v in f[x]) for x in flags]
                        if all(t in idx for t in triples):
                            image = [idx[t] for t in triples]
                            assert set(image) == set(targets)
                            self.charts.append(tuple(zip(flags, image)))


class Problem:
    def __init__(self, geo, h):
        # Distinct full physical flags have no stabilizer. Order each block
        # canonically only to exchange and compare individual marked solutions.
        self.reps = sorted(
            {min(geo.action[g][i] for g in h) for i in range(len(geo.flags))}
        )
        assert len(self.reps) * len(h) == len(geo.flags)
        repno = {r: i for i, r in enumerate(self.reps)}
        self.orbit = q = [
            repno[min(geo.action[g][i] for g in h)] for i in range(len(geo.flags))
        ]
        self.s1, self.s2, self.s3 = (
            [q[s[i]] for i in self.reps] for s in (geo.s1, geo.s2, geo.s3)
        )
        self.p = [geo.orders[i] for i in self.reps]
        self.tag = [geo.tags[i] for i in self.reps]
        # One variable identifies two entire facet orbits isometrically.
        # Test invariance in both directions before accepting the variable.
        unique = set()
        for chart in geo.charts:
            relation = {(q[a], q[b]) for a, b in chart} | {
                (q[b], q[a]) for a, b in chart
            }
            if len({a for a, b in relation}) == len(relation):
                unique.add(tuple(sorted(relation)))
        self.options = sorted(unique)
        for opt in self.options:
            end = dict(opt)
            for x, y in opt:
                assert end[y] == x and self.tag[y] == self.tag[x]
                assert end[self.s2[x]] == self.s2[y] and end[self.s3[x]] == self.s3[y]
        self.rows = [[] for _ in self.reps]
        self.step = [{} for _ in self.reps]
        for i, opt in enumerate(self.options, 1):
            for a, b in opt:
                self.rows[a].append(i)
                dest = self.s1[b]
                assert dest not in self.step[a]
                self.step[a][dest] = i
