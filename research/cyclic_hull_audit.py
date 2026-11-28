"""Enumerate true convex facets first for every binary seed of the cyclic (3,3) cube.

Standalone verifier (Python 3.9+ and SymPy). No imports from the earlier
candidate or link scripts. Coordinates of a site are its six mirror products.
"""
from collections import Counter, defaultdict
from itertools import combinations, product
from functools import lru_cache

import sympy as sp

INDICES = range(6)
# H = 2G. Four independent mirror products suffice for the Lorentz form.
H = sp.Matrix(6, 6, lambda i, j: (2, -1, 0, -3, 0, -1)[(i-j) % 6])
PIVOTS = H.rref()[1]
K = 2 * H.extract(PIVOTS, PIVOTS).inv()
EXTEND = H[:, PIVOTS] * H.extract(PIVOTS, PIVOTS).inv()
REFLECTION_COLUMNS = [tuple(map(int, H[:, i])) for i in INDICES]


def product_form(u, v):
    return (sp.Matrix([u[i] for i in PIVOTS]).T * K
            * sp.Matrix([v[i] for i in PIVOTS]))[0]


def chamber_corners():
    # Solve in the image of the Gram matrix, using an affine timelike chart.
    found = {}
    for ids in combinations(INDICES, 3):
        constraints = EXTEND[list(ids), :].col_join(sp.ones(1, 6) * EXTEND)
        if constraints.det() == 0:
            continue
        y = tuple(EXTEND * constraints.inv() * sp.Matrix([0, 0, 0, -1]))
        if max(y) <= 0:
            assert tuple(i for i in INDICES if y[i] == 0) == ids
            assert product_form(y, y) < 0
            found[ids] = y
    assert len(found) == 8
    assert all((i+3) % 6 not in ids for ids in found for i in ids)
    return found


def material_masks():
    results = {}
    for bits in product((0, 1), repeat=6):
        if not any(bits):
            continue
        y = tuple(-bit for bit in bits)
        if tuple(EXTEND * sp.Matrix([y[i] for i in PIVOTS])) == y:
            norm = product_form(y, y)
            assert norm < 0
            results[''.join(map(str, bits))] = 1 - 2/norm
    return results


def reflect(y, i):
    return tuple(a-y[i]*b for a, b in zip(y, REFLECTION_COLUMNS[i]))


def orbit(seed, generators, action):
    found = {seed}
    queue = [seed]
    for point in queue:
        for i in generators:
            other = action(point, i)
            if other not in found:
                found.add(other)
                queue.append(other)
    return found


def subtract(u, v):
    return tuple(a-b for a, b in zip(u, v))


def cross(u, v):
    return (u[1]*v[2]-u[2]*v[1], u[2]*v[0]-u[0]*v[2], u[0]*v[1]-u[1]*v[0])


def hull_graph(cell):
    """Exhaust supporting triples in an injective affine 3-coordinate chart."""
    sites = sorted(cell)
    deltas = sp.Matrix([subtract(v, sites[0]) for v in sites])
    columns = deltas.rref()[1]
    if len(columns) < 3:
        return None
    assert len(columns) == 3
    chart = {v: tuple(v[i] for i in columns) for v in sites}
    facets = set()
    for a, b, c in combinations(sites, 3):
        origin = chart[a]
        normal = cross(subtract(chart[b], origin), subtract(chart[c], origin))
        if not any(normal):
            continue
        values = {v: sum(n*(x-o) for n, x, o in zip(normal, q, origin))
                  for v, q in chart.items()}
        if min(values.values()) == 0 or max(values.values()) == 0:
            facets.add(frozenset(v for v in sites if values[v] == 0))
    edges = set()
    for f, g in combinations(facets, 2):
        pair = f & g
        if len(pair) >= 2:
            assert len(pair) == 2
            edges.add(tuple(sorted(pair)))
    return facets, edges


def verify_cell(cell, graph, distance, length):
    facets, edges = graph
    assert len(cell) - len(edges) + len(facets) == 2
    assert all(distance(u, v) == length for u, v in edges)
    for f in facets:
        boundary = [e for e in edges if set(e) <= f]
        assert Counter(v for e in boundary for v in e) == {v: 2 for v in f}
        # Walk the convex face boundary, verify every turn intrinsically.
        current = min(f)
        previous = None
        visited = set()
        while current not in visited:
            visited.add(current)
            neighbors = sorted(v for e in boundary if current in e for v in e if v != current)
            u, v = neighbors
            cosine = (length**2-distance(u, v))/(length**2-1)
            d = {3: 1, 4: 2, 6: 3}[len(f)]
            assert cosine == 1 - d/(length+1)
            following = v if u == previous else u
            previous, current = current, following
        assert current == min(f) and visited == f
    return tuple(sorted(Counter(map(len, facets)).items()))


def star(mask, corners):
    seed = tuple(-int(b) for b in mask)
    norm = product_form(seed, seed)
    length = 1 - 2/norm

    @lru_cache(None)
    def distance(u, v):
        return product_form(u, v)/norm

    base = {}
    for ids, center in corners.items():
        cell = frozenset(orbit(seed, ids, reflect))
        graph = hull_graph(cell)
        if graph is None:
            continue
        assert len({product_form(v, center) for v in cell}) == 1
        signature = verify_cell(cell, graph, distance, length)
        base[cell] = (signature, graph)

    def move_cell(cell, i):
        return frozenset(reflect(v, i) for v in cell)

    # Each word in the seed stabilizer transports all incidences isometrically.
    link_polygons = {}
    edge_types = {}
    face_sides = {}
    cell_counts = Counter()
    for cell, (signature, (facets, edges)) in base.items():
        neighbors = frozenset(v for e in edges if seed in e for v in e if v != seed)
        assert len(neighbors) >= 3
        face_orders = {}
        for u, v in combinations(neighbors, 2):
            orders = [len(f) for f in facets if {seed, u, v} <= f]
            if orders:
                assert len(orders) == 1
                face_orders[frozenset((u, v))] = orders[0]
        assert len(face_orders) == len(neighbors)
        queue = [(cell, neighbors, face_orders)]
        for current, tri, sides in queue:
            if current in link_polygons:
                assert link_polygons[current] == tri
                continue
            link_polygons[current] = tri
            face_sides[tri] = set(sides)
            cell_counts[len(current)] += 1
            for pair, order in sides.items():
                assert edge_types.setdefault(pair, order) == order
            for i, b in enumerate(mask):
                if b == '0':
                    queue.append((move_cell(current, i), move_cell(tri, i),
                                  {move_cell(pair, i): p for pair, p in sides.items()}))
    faces = set(link_polygons.values())
    assert len(faces) == len(link_polygons)
    link_edges = Counter(frozenset(pair) for face in faces for pair in face_sides[face])
    assert set(link_edges.values()) == {2} and set(link_edges) == set(edge_types)
    nodes = set.union(set(), *faces)
    assert len(nodes)-len(link_edges)+len(faces) == 2
    # At a link vertex the incident polygons must make one closed fan.
    # For a triangle record its opposite face order as well (0 for other polygons).
    coronas = Counter()
    for v in nodes:
        fan = defaultdict(set)
        labels = []
        for t in faces:
            if v not in t:
                continue
            a, b = (next(iter(pair-{v})) for pair in face_sides[t] if v in pair)
            fan[a].add(b)
            fan[b].add(a)
            side = lambda i, j: edge_types[frozenset((i, j))]
            labels.append((*sorted((side(v, a), side(v, b))), side(a, b) if len(t) == 3 else 0))
        assert all(len(adj) == 2 for adj in fan.values())
        visited = set()
        queue = [next(iter(fan))]
        for u in queue:
            if u not in visited:
                visited.add(u)
                queue.extend(fan[u]-visited)
        assert visited == set(fan)
        coronas[tuple(sorted(Counter(labels).items()))] += 1
    signatures = {len(cell): sig for cell, (sig, _) in base.items()}
    assert all(signatures[len(cell)] == sig for cell, (sig, _) in base.items())
    print(mask, 'cosh', length, 'cells', sorted(cell_counts.items()),
          'link', (len(nodes), len(link_edges), len(faces)), 'facet counts', signatures)
    for fan, count in sorted(coronas.items()):
        print(' ', count, 'edge directions with', dict(fan))
    return length, cell_counts, (len(nodes), len(link_edges), len(faces)), coronas


def main():
    corners = chamber_corners()
    masks = material_masks()
    print('material masks', sorted(masks.items()))
    def rotations(word):
        return {word[i:]+word[:i] for i in INDICES}
    assert set(masks) == rotations('111000') | rotations('101010') | {'111111'}
    result = star('111000', corners)
    assert result[:3] == (8, {4: 8, 12: 24, 24: 24}, (30, 84, 56))
    assert star('101010', corners)[:3] == (sp.Rational(9, 2), {6: 6, 8: 8, 12: 12}, (24, 48, 26))
    assert star('111111', corners)[:3] == (sp.Rational(3, 2), {8: 2, 24: 6}, (6, 12, 8))


if __name__ == '__main__':
    main()
