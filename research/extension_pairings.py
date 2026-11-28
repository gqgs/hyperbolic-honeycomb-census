"""Classify extensions when every link symmetry extends to the honeycomb."""
from collections import Counter
from itertools import combinations

from global_link_gluing import PAIRINGS, verify
from link_flag_transport import Flags
from octant_regluings import regluings


def edge_options(fl):
    """Maps on a whole edge orbit, together with their inverse maps."""
    options = {}
    for u, flags in fl.by_edge.items():
        source = frozenset(fl.orbits[i] for i in flags)
        if source in options:
            continue
        charts = set()
        for v in fl.by_edge:
            for chart in fl.matches[u,v]:
                pairs = {(fl.orbits[i],fl.orbits[j]) for i,j in chart.items()}
                inverse = {(j,i) for i,j in pairs}
                relation = pairs | inverse
                # A physical fan is fully covered. A function on this union
                # is automatically an involution with image equal to domain.
                if len(dict(relation)) == len(relation):
                    charts.add(tuple(sorted(relation)))
        options[source] = sorted(charts)
    return options


def pairings(fl):
    choices = edge_options(fl)
    change_edge = [fl.orbits[fl.s1[r]] for r in fl.reps]
    orders = [fl.p[r] for r in fl.reps]

    def closes(partial):
        for start, p in enumerate(orders):
            x = start
            for step in range(p):
                if x not in partial:
                    break
                x = change_edge[partial[x]]
            else:
                if x != start:
                    return False
        return True

    def search(partial):
        if len(partial) == len(fl.reps):
            yield tuple(partial[i] for i in range(len(fl.reps)))
            return
        best = None
        for block, possibilities in choices.items():
            if not block.isdisjoint(partial):
                assert block <= partial.keys()
                continue
            available = []
            for pairs in possibilities:
                extension = dict(pairs)
                if extension.keys().isdisjoint(partial):
                    enlarged = partial | extension
                    if closes(enlarged):
                        available.append(enlarged)
            if not available:
                return
            if best is None or len(available) < len(best):
                best = available
        for enlarged in best:
            yield from search(enlarged)

    return sorted(search({}))


def neighbor_options(fl):
    return Counter(len({fl.orbits[chart[flags[0]]] for v in fl.by_edge
                        for chart in fl.matches[u,v]}) for u,flags in fl.by_edge.items())


def witnesses(solutions):
    if len(solutions) == 1:
        return (), [()]
    for count in range(1,len(solutions)):
        for indices in combinations(range(len(solutions[0])),count):
            images = [tuple(sol[i] for i in indices) for sol in solutions]
            if len(set(images)) == len(images):
                return indices, images
    raise AssertionError('Duplicate permutations')


def main():
    expected = {(24,0,0,0,6):1, (21,3,0,3,3):2, (18,6,1,4,1):4,
                (15,9,3,3,0):2, (12,12,6,0,0):1, (18,6,0,6,0):0}
    for hist,(faces,_) in regluings().items():
        fl = Flags(faces)
        solutions = pairings(fl)
        assert len(solutions) == len(set(solutions)) == expected[hist]
        physical = neighbor_options(fl)
        if hist in ((24,0,0,0,6),(12,12,6,0,0)):
            assert physical == {1:30}
        if not solutions:
            print(hist,'no full-stabilizer pairing')
            continue
        transpositions = [tuple((i,j) for i,j in enumerate(sol) if i < j) for sol in solutions]
        assert PAIRINGS[hist] in transpositions
        for pairs in transpositions:
            counts, _, order = verify(hist, faces, transpositions=pairs)
            assert counts == {4:8, 12:24, 24:24} and order == len(fl.group)
        print(hist,len(solutions),'certified extensions; witness orbits and images:',witnesses(solutions))
        print('  distinct neighbor placements per direction (number: frequency)',dict(sorted(physical.items())))


if __name__ == '__main__':
    main()
