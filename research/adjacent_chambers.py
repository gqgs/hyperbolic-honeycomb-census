"""Exact binary seed search in the compact alternating (3,4) and (3,5) cubes.

Use a rational polynomial quotient for all field equalities. The larger root
of the polynomial for d is the ultraparallel separation; see audit.md.
"""
from itertools import combinations, product
from collections import Counter

import sympy as sp


def verify(q):
    e, d = sp.symbols('e d')
    c = sp.Rational(1, 2)
    minimal = 2*e**2-1 if q == 4 else 4*e**2-2*e-1
    relation = d*d - (c+e)*d + c*c+e*e-c*e-1
    # For q=5 the quadratic splits in Q(e); the larger root is 2e.
    # For q=4 its discriminant has norm -23/16, so it cannot be a square.
    defining = relation if q == 4 else d-2*e
    basis = sp.groebner([minimal, defining], d, e, domain=sp.QQ)
    def reduce(x):
        return basis.reduce(sp.sympify(x).expand())[1]

    assert reduce(relation) == 0
    # Check the intended real embedding entirely by rational isolating bounds.
    # These inequalities give 1/2 < e < 5/6, the positive root in both cases.
    assert minimal.subs(e, c) < 0 < minimal.subs(e, sp.Rational(5, 6))
    # Vertex Gram determinants are 1 or 1-c^2-e^2 > 0.
    assert 1 - c*c - sp.Rational(5, 6)**2 > 0
    s = c+e+d
    T = sp.Matrix([[c, d, e], [e, c, d], [d, e, c]])
    J = sp.ones(3)
    assert (T*T.T-sp.eye(3)-(s*s-1)*J/3).applyfunc(reduce) == sp.zeros(3)
    G = sp.eye(3).row_join(-T).col_join((-T.T).row_join(sp.eye(3)))
    opposites = ((0, 4), (1, 5), (2, 3))  # even block, then odd block
    triples = list(product(*opposites))
    types = Counter()
    for ids in triples:
        entries = sorted(str(-G[i, j]) for i, j in combinations(ids, 2))
        types[tuple(entries)] += 1
        expected = 1 if entries == ['0', '0', '0'] else 1 - c*c-e*e
        assert reduce(G.extract(ids, ids).det()-expected) == 0
    assert types == {('0', '0', '0'): 2, ('0', '1/2', 'e'): 6}

    center = sp.eye(3)-J/3
    accepted = {}
    for bits in product((0, 1), repeat=6):
        if not any(bits):
            continue
        u = sp.Matrix(bits[::2])
        v = sp.Matrix(bits[1::2])
        residual = center * (v+T.T*u)
        if any(reduce(x) != 0 for x in residual):
            continue
        assert len(set(u)) == len(set(v)) == 1
        a, b = u[0], v[0]
        numerator = 3*(a*a+2*s*a*b+b*b)
        denominator = 1-s*s
        # Solve the two constant-mode equations before Lorentz normalization.
        p, r = a+s*b, b+s*a
        assert reduce(p-s*r-a*denominator) == reduce(r-s*p-b*denominator) == 0
        assert reduce(3*(a*p+b*r)-numerator) == 0
        name = ''.join(map(str, bits))
        cosh = (s+2)/3 if a == b else (1+2*s*s)/3
        assert reduce((cosh-1)*numerator+2*denominator) == 0
        accepted[name] = reduce(cosh)
    assert set(accepted) == {'010101', '101010', '111111'}

    group_order = 4/(c+sp.Rational(1, 3)+sp.Rational(1, q)-1)
    facets = {2*m: group_order/(2*m) for m in (2, 3, q)}
    assert group_order - 3*group_order/2 + sum(facets.values()) == 2
    print(f'(3,{q}) masks', accepted, 'full-ring chain cell vertices',
          group_order, 'support polygons', facets)
    # A rank-two pair with one ring gives an m-gon when m >= 3.
    # The orthogonal endpoint pair gives a square only with both rings.
    for middle_ring in (True, False):
        n = group_order / (4 if middle_ring else 2)
        faces = Counter()
        for m in (3, q):
            faces[m] += group_order/(2*m)
        if not middle_ring:
            faces[4] += group_order/4
        edges = sum(p*k for p, k in faces.items())/2
        assert n-edges+sum(faces.values()) == 2 and 2*edges/n == 4
        print('  alternating chain cell:', n, 'vertices, polygons', dict(faces))
    # Orbit-stabilizer in the seed group A1^3, one base cube, three corners
    # of each chain type. Only generators through both endpoints can fix both.
    per_seed = Counter()
    for ids in triples:
        inactive = sum(i >= 3 for i in ids)
        if inactive < 3:
            per_seed[inactive] += 8 // (2**inactive)
    assert per_seed == {0: 8, 1: 12, 2: 6}
    print('  alternating link (24,48,26): 8 cubes, 12 endpoint-ring cells, 6 middle-ring cells')


if __name__ == '__main__':
    for q in (4, 5):
        verify(q)
