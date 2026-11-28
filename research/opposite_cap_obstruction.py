"""Integral polygon-count obstruction for the link with two opposite caps."""
from collections import Counter, defaultdict

from link_flag_transport import Flags
from octant_regluings import regluings

# On sorted full-link flag orbits. Unlisted entries have weight zero.
WEIGHTS = {(8, 4): -1, (8, 14): 1, (11, 11): -2, (11, 17): -1,
           (14, 8): -1, (17, 21): 1, (19, 4): -3, (19, 5): 2,
           (21, 17): 10, (24, 11): 2, (24, 17): -1, (24, 24): -2,
           (26, 4): 1, (26, 5): -3}
POTENTIAL = {11: 1, 27: -2}


def closed_walks(outgoing, orders):
    """Enumerate directed walks of the prescribed length modulo cyclic shift."""
    def extend(path, p):
        if len(path) == p:
            if path[0] in outgoing[path[-1]]:
                yield min(path[i:] + path[:i] for i in range(p))
            return
        for y in outgoing[path[-1]]:
            yield from extend(path + (y,), p)
    return {cycle for x, p in enumerate(orders) for cycle in extend((x,), p)}


def main():
    fl = Flags(regluings()[(18, 6, 0, 6, 0)][0])
    assert len(fl.group) == 12 and len(fl.reps) == 28
    charts = set()
    for matches in fl.matches.values():
        for chart in matches:
            # Move across a honeycomb edge, then take the next edge of the
            # selected polygon at the new vertex. Keep the selected 3-cell.
            pairs = Counter((fl.orbits[x], fl.orbits[fl.s1[y]]) for x, y in chart.items())
            charts.add(tuple(sorted(pairs.items())))
    assert len(charts) == 7
    outgoing = defaultdict(set)
    for chart in charts:
        assert sum(n*(WEIGHTS.get((x,y), 0) + POTENTIAL.get(x, 0)) for (x,y),n in chart) == 0
        for (x,y), n in chart:
            outgoing[x].add(y)
    orders = [fl.p[i] for i in fl.reps]
    assert all(orders[x] == orders[y] for x in outgoing for y in outgoing[x])
    walks = closed_walks(outgoing, orders)
    weights = Counter(sum(WEIGHTS.get((x,y), 0) for x,y in zip(c, c[1:]+c[:1])) for c in walks)
    assert weights == {0: 39, -9: 2, -6: 2, -5: 1, -4: 1, -2: 1, -1: 1}
    per_vertex = -sum(POTENTIAL.get(fl.orbits[i], 0) for i in range(len(fl.ff)))
    assert per_vertex == 12
    print(len(charts), 'chart signatures;', len(walks), 'closed polygon walks.')
    print('Walk sums:', dict(sorted(weights.items())), 'but the sum per vertex is', per_vertex)


if __name__ == '__main__':
    main()
