"""Inverse metric and exhaustive local edge-fan test for three specified cell types."""
from collections import Counter
from itertools import combinations_with_replacement, product
from math import gcd

import sympy as sp

# (side at first face, side at second face, side opposite the link angle)
CORNERS = ((3, 3, 3), (3, 6, 6), (4, 6, 6), (6, 6, 3), (6, 6, 4))
GAUSSIANS = ((8, 15), (2, 9), (1, 3), (4, 3), (3, 4))


def inverse_metric():
    t = sp.symbols('t', positive=True)  # 1 + cosh(edge) > 2
    side = {p: 1-d/t for p, d in ((3, 1), (4, 2), (6, 3))}
    def angle_cos(opposite):
        return sp.factor((side[opposite]-side[6]**2)/(1-side[6]**2))
    a, b = angle_cos(3), angle_cos(4)
    polynomial = sp.factor(sp.together(a*a+b*b-1).as_numer_denom()[0])
    assert sp.solve(polynomial, t) == [sp.Rational(9, 5), 9]
    assert (a.subs(t, 9), b.subs(t, 9)) == (sp.Rational(4, 5), sp.Rational(3, 5))
    print('Four of each hexagon-hexagon corner force 1+cosh(edge) = 9.')
    for (i, j, k), (x, y) in zip(CORNERS, GAUSSIANS):
        u, v, w = (side[p].subs(t, 9) for p in (i, j, k))
        c = (w-u*v)/sp.sqrt((1-u*u)*(1-v*v))
        assert sp.simplify(c - x/sp.sqrt(x*x+y*y)) == 0
    # All angles exceed pi/5. The largest cosine is 4/5 < cos(pi/5).
    assert all(25*x*x <= 16*(x*x+y*y) for x, y in GAUSSIANS)
    assert 11**2 < 5 * 5**2  # 4/5 < (1+sqrt(5))/4


def single_turn(word):
    x, y = 1, 0
    turns = 0
    for idx in word:
        a, b = GAUSSIANS[idx]
        nx, ny = x*a-y*b, x*b+y*a
        # Each increment is in (0, pi/2). A negative-to-nonnegative
        # imaginary transition crosses the positive real ray exactly once.
        turns += y < 0 <= ny
        g = gcd(nx, ny)
        x, y = nx//g, ny//g
    return x > 0 and y == 0 and turns == 1


def admits_matching_faces(word):
    # The two incident face orders of a wedge are endpoints in a multigraph.
    # A closed cyclic ordering is exactly an Euler circuit on its support.
    degree = Counter()
    adj = {}
    for idx in word:
        i, j, _ = CORNERS[idx]
        degree.update((i, j))
        adj.setdefault(i, set()).add(j)
        adj.setdefault(j, set()).add(i)
    visited = set()
    stack = [next(iter(degree))]
    while stack:
        v = stack.pop()
        if v not in visited:
            visited.add(v)
            stack.extend(adj[v]-visited)
    return all(n % 2 == 0 for n in degree.values()) and visited == set(degree)


def main():
    inverse_metric()
    accepted = set()
    for n in range(3, 10):
        for word in combinations_with_replacement(range(len(CORNERS)), n):
            if single_turn(word) and admits_matching_faces(word):
                counts = tuple(word.count(i) for i in range(len(CORNERS)))
                accepted.add(counts)
                print('admissible corner multiplicities', counts)
    ordered = [(1, 2, 2, 0, 0), (1, 2, 0, 1, 2), (0, 0, 4, 2, 0),
               (0, 0, 2, 3, 2), (0, 0, 0, 4, 4)]
    assert accepted == set(ordered)
    # Eight tetrahedra, 24 truncated tetrahedra and 24 truncated octahedra
    # give 24/48/48/24/24 occurrences of the five corner types.
    histograms = []
    for c, d, e in product(range(7), repeat=3):
        if c+d+e != 6:
            continue
        b = 2*c+d
        counts = (24-b, b, c, d, e)
        inventory = tuple(sum(n*fan[j] for n, fan in zip(counts, ordered))
                          for j in range(5))
        assert sum(counts) == 30 and inventory == (24, 48, 48, 24, 24)
        histograms.append(counts)
    assert len(histograms) == 28 and (24, 0, 0, 0, 6) in histograms
    print('28 aggregate histograms pass the incidence equations.')


if __name__ == '__main__':
    main()
