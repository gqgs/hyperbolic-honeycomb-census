"""Enumerate normalized local spherical completions using only local fan counts.

The branch certificate includes every metric alternative, including those cut
by an inventory, directed-edge or fan constraint. No supporting plane or vertex
bound is used. The six cap representatives are consulted after the search.
"""
import argparse
from collections import Counter
from itertools import product
from pathlib import Path

from exact_link_enumeration import INVENTORY, OPTIONS, ROOT, constructed_signatures, third_vertex, wedge_indices
from octant_regluings import FANS


def canonical(points):
    a, b, c = points
    return min((a, b, c), (b, c, a), (c, a, b))


class Search:
    def __init__(self, reverse=False):
        self.reverse = reverse
        self.used = []
        self.boundaries = {}
        self.shape_count = Counter()
        self.corner_count = Counter()
        self.faces = {}
        self.rows = {}
        self.gates = []
        self.solutions = []
        self.tests = Counter()
        self.visits = 0
        self.allowed = {tuple(v) for f in FANS for v in product(*(range(n + 1) for n in f))}
        self.root = self.face((*ROOT, 8, 8, 8, 0))

    def face(self, t):
        a, b, c, g, h, k, shape = t
        points = canonical((a, b, c))
        wedge = dict(zip((a, b, c), wedge_indices(g, h, k)))
        data = (points, shape, tuple(wedge[p] for p in points))
        return self.faces.setdefault(data, len(self.faces))

    def push(self, t, i):
        a, b, c, g, h, k, shape = t
        for u, v, w in ((a, b, g), (b, c, k), (c, a, h)):
            assert (u, v) not in self.boundaries
            self.boundaries[u, v] = (w, i)
        self.used.append((t, i))
        self.shape_count[shape] += 1
        for p, j in zip(t[:3], wedge_indices(g, h, k)):
            self.corner_count[p, j] += 1

    def pop(self):
        t, _ = self.used.pop()
        a, b, c, g, h, k, shape = t
        for uv in ((a, b), (b, c), (c, a)):
            del self.boundaries[uv]
        self.shape_count[shape] -= 1
        for p, j in zip(t[:3], wedge_indices(g, h, k)):
            self.corner_count[p, j] -= 1

    def alternatives(self, a, b, g):
        result = []
        for shape, h, k in OPTIONS[g]:
            c = third_vertex(a, b, g, h, k, shape)
            t = (a, b, c, g, h, k, shape)
            reason = None
            if self.shape_count[shape] == INVENTORY[shape]:
                reason = ("stock", shape)
            else:
                for edge in ((b, c), (c, a)):
                    if edge in self.boundaries:
                        reason = ("edge", self.boundaries[edge][1])
                        break
                if reason is None:
                    for p, j in zip((a, b, c), wedge_indices(g, h, k)):
                        cols = tuple(self.corner_count[p, h] + (h == j) for h in range(5))
                        if cols not in self.allowed:
                            reason = ("fan", p)
                            break
            result.append((t, reason))
        return result

    def gate(self, data, extra=None):
        selected = [i for _, i in self.used]
        if extra is not None:
            selected.append(extra)
        assert len(selected) == len(set(selected))
        self.gates.append((sum(1 << i for i in selected), data))
        return len(self.gates) - 1

    def walk(self):
        self.visits += 1
        best = None
        score = 10
        edge_items = self.boundaries.items()
        for (b, a), (g, owner) in reversed(edge_items) if self.reverse else edge_items:
            if (a, b) in self.boundaries:
                continue
            rows = self.alternatives(a, b, g)
            count = sum(reason is None for _, reason in rows)
            if count < score:
                best = (a, b, owner, rows)
                score = count
                if count <= 1:
                    break
        if best is None:
            if len(self.used) != 56:
                raise ValueError("closed proper component requires a geometric connectivity argument")
            leaf = tuple(sorted(i for _, i in self.used))
            assert len(set(leaf)) == 56 and leaf not in self.solutions
            self.solutions.append(leaf)
            return self.gate(("leaf", len(self.solutions) - 1))
        a, b, owner, rows = best
        alts = tuple(self.face(t) for t, _ in rows)
        rule = self.rows.setdefault((owner, a, b, alts), len(self.rows))
        children = []
        for (t, reason), i in zip(rows, alts):
            if reason is not None:
                self.tests[reason[0]] += 1
                reason_kind, value = reason
                if reason_kind == "stock":
                    core = [j for old, j in self.used if old[-1] == value]
                elif reason_kind == "fan":
                    core = [j for old, j in self.used if value in old[:3]]
                else:
                    core = [value]
                child = self.gate((reason_kind, value, tuple(core + [i])), i)
            else:
                self.push(t, i)
                child = self.walk()
                self.pop()
            children.append(child)
        return self.gate(("branch", rule, tuple(children)))

    def finish(self):
        self.push((*ROOT, 8, 8, 8, 0), self.root)
        self.end = self.walk()
        faces = list(self.faces)
        def signature(leaf):
            return frozenset(tuple(sorted(faces[i][0])) for i in leaf)
        return {signature(s) for s in self.solutions}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--reverse", action="store_true")
    ap.add_argument("--lean-dir", type=Path)
    arg = ap.parse_args()
    s = Search(arg.reverse)
    actual = s.finish()
    expected = constructed_signatures()
    assert actual == expected.keys()
    print("visited", s.visits, "coordinate fillings", len(actual), "named histograms", len(set(expected.values())))
    print("selected walls", len(s.rows), "named faces", len(s.faces), "trace entries", len(s.gates), "cuts", dict(s.tests))
    if arg.lean_dir:
        from local_fan_trace_lean import emit
        emit(s, arg.lean_dir)


if __name__ == "__main__":
    main()
