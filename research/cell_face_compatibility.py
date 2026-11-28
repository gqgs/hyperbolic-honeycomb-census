"""Test necessary whole-face compatibility for cell decorations by a fixed link.

The search uses exact hulls of the three prescribed solids and all permitted
ordered corner states. No group of symmetries of the ambient tiling is assumed.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product

from cyclic_hull_audit import hull_graph
from global_link_gluing import reflected_sites, reflection
from link_flag_transport import Flags
from octant_regluings import regluings
from waterman_link_certificate import dot

TYPES = ((8,8,8), (8,6,6), (7,6,6))
ORDERS = {8:3, 7:4, 6:6}


def canonical_cycle(word):
    """Preserve direction. The opposite traversal is generated separately."""
    return min(word[i:] + word[:i] for i in range(len(word)))


def polygon_structure(vertices, products, reverse):
    """Read cyclic boundaries and the three ordered neighbors from actual hull faces."""
    cell = reflected_sites(tuple(reflection(v) for v in vertices))
    facets, edges = hull_graph(cell)
    sites = sorted(cell)
    index = {v:i for i,v in enumerate(sites)}
    neighbors = defaultdict(set)
    for a,b in edges:
        x,y = index[a], index[b]
        neighbors[x].add(y)
        neighbors[y].add(x)
    faces = []
    corner_order = {}
    for facet in facets:
        ids = {index[v] for v in facet}
        start = min(ids)
        previous, current = start, min(neighbors[start] & ids)
        cycle = [start]
        while current != start:
            cycle.append(current)
            following, = (neighbors[current] & ids) - {previous}
            previous, current = current, following
            assert len(cycle) <= len(ids)
        assert set(cycle) == ids
        for i,x in enumerate(cycle):
            pair = frozenset((cycle[i-1], cycle[(i+1) % len(cycle)]))
            corner_order[x,pair] = len(cycle)
        faces.extend((tuple(cycle), tuple(reversed(cycle))))
    slots = []
    for x in range(len(sites)):
        orders = tuple(ORDERS[p] for p in products)
        choose = max if reverse else min
        slots.append(choose(t for t in permutations(neighbors[x])
                         if tuple(corner_order[x,frozenset(pair)]
                                  for pair in combinations(t,2)) == orders))
    words = []
    edge_flags = {}
    for face in sorted(faces, reverse=reverse):
        walk = []
        for i,x in enumerate(face):
            y = face[(i+1) % len(face)]
            z = face[(i+2) % len(face)]
            a, b = slots[x].index(y), slots[x].index(face[i-1])
            c, d = slots[y].index(x), slots[y].index(z)
            # An independent metric check on the cyclic boundary indexing.
            # The edge bisector sends the preceding corner to the next one.
            normal = tuple(q-p for p,q in zip(sites[x],sites[y]))
            w = sites[face[i-1]]
            scale = Fraction(7*dot(w[:3],normal[:3])-w[3]*normal[3],7)
            assert tuple(p-scale*q for p,q in zip(w,normal)) == sites[z]
            walk.append((x,a,b))
            if x < y:
                edge_flags.setdefault((x,y), (a,b,c,d))
        words.append(walk)
    assert len(edge_flags) == len(edges) and sum(map(len,words)) == 6*len(cell)
    return len(cell), edge_flags, words


def assignments(size, state_count, constraints):
    """Enumerate all complete assignments using lossless binary-domain filtering."""
    def visit(domains):
        while True:
            changed = False
            for x,y,allowed in constraints:
                possible = [(a,b) for a,b in allowed if a in domains[x] and b in domains[y]]
                if not possible:
                    return
                left, right = map(set, zip(*possible))
                if left != domains[x] or right != domains[y]:
                    domains[x], domains[y] = left, right
                    changed = True
            if not changed:
                break
        choices = [i for i,d in enumerate(domains) if len(d) > 1]
        if not choices:
            yield tuple(next(iter(d)) for d in domains)
            return
        x = min(choices, key=lambda i: len(domains[i]))
        for a in sorted(domains[x]):
            child = domains.copy()
            child[x] = {a}
            yield from visit(child)
    yield from visit([set(range(state_count)) for _ in range(size)])


def decorations(fl, reverse):
    # Observing one ordered flag at each end fixes the entire physical chart.
    # Taking K orbits independently makes this criterion independent of frames.
    pairs = {(fl.orbits[i],fl.orbits[j]) for charts in fl.matches.values()
             for chart in charts for i,j in chart.items()}
    counts = Counter()
    for products in TYPES:
        states = [fl.ff[r] for r in fl.reps
                  if tuple(dot(fl.verts[a],fl.verts[b]) for a,b in combinations(fl.ff[r],2)) == products]
        vertices = [fl.verts[i] for i in states[0]]
        size, edges, walks = polygon_structure(vertices, products, reverse)
        flag = {(s,i,j):fl.orbits[fl.index[t[i],t[j],t[3-i-j]]]
                for s,t in enumerate(states) for i,j in permutations(range(3),2)}
        constraints = []
        for (x,y),(a,b,c,d) in sorted(edges.items()):
            possibilities = {(s,t) for s,t in product(range(len(states)),repeat=2)
                             if (flag[s,a,b],flag[t,c,d]) in pairs}
            constraints.append((x,y,possibilities))
        for state in assignments(size,len(states),constraints):
            words = frozenset(canonical_cycle(tuple(flag[state[x],a,b] for x,a,b in walk))
                              for walk in walks)
            counts[size,words] += 1
    return counts


def survivors(hist, reverse=False):
    fl = Flags(regluings()[hist][0])
    pool = decorations(fl, reverse)
    switch = tuple(fl.orbits[fl.s3[r]] for r in fl.reps)
    history = []
    while True:
        totals = Counter()
        for (size,words),n in pool.items():
            totals[size] += n
        history.append(tuple(totals[k] for k in (4,12,24)))
        available = {w for size,words in pool for w in words}
        mates = {w:canonical_cycle(tuple(switch[i] for i in w)) for w in available}
        keep = {key:n for key,n in pool.items()
                if all(mates[w] in available for w in key[1])}
        if len(keep) == len(pool):
            return history
        pool = keep


if __name__ == '__main__':
    negative = survivors((18,6,0,6,0))
    assert negative == [(10,96,9282),(10,26,66),(10,26,10),(10,1,10),
                        (1,1,0),(1,0,0),(0,0,0)]
    assert survivors((18,6,0,6,0), reverse=True) == negative
    print('Opposite caps, both frame choices, counts T/U/V by round:', negative)
    for hist in ((24,0,0,0,6),(12,12,6,0,0)):
        control = survivors(hist)
        assert all(control[-1])
        print(hist,'positive control:',control)
