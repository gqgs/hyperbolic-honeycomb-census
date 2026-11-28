"""Rational frame transport from a model corner to each of the 336 link triangles.

The source and target have unit time-like homogeneous columns. The first column
is the site and the three others are its adjacent sites. The generator chooses
a permutation matching their Gram entries. Lean checks the resulting matrices,
their inverses and every transformed model vertex.
"""

from fractions import Fraction as Q
from itertools import permutations, product
from math import gcd, lcm, isqrt

from generate import CAPSETS, HERE
from audit_geometry import coordinates, dot, faces


def inverse(a):
    tab = [list(map(Q, row)) + [Q(i == j) for j in range(4)] for i, row in enumerate(a)]
    for i in range(4):
        k = next(k for k in range(i, 4) if tab[k][i])
        tab[i], tab[k] = tab[k], tab[i]
        d = tab[i][i]
        tab[i] = [x / d for x in tab[i]]
        for k in range(4):
            if k != i:
                c = tab[k][i]
                tab[k] = [x - c * y for x, y in zip(tab[k], tab[i])]
    return [r[4:] for r in tab]


def mult(a, b):
    return [[dot(x, y) for y in zip(*b)] for x in a]


def intmat(a):
    den = lcm(*(x.denominator for r in a for x in r))
    integer = [[int(den * x) for x in r] for r in a]
    div = gcd(*(x for r in integer for x in r))
    return [[x // div for x in r] for r in integer], Q(den, div)


def solids():
    tet = sorted(a for a in product((-1, 1), repeat=3) if a[0] * a[1] * a[2] == 1)
    tt = sorted(tuple(2 * x + y for x, y in zip(a, b)) for a, b in permutations(tet, 2))
    octa = sorted(a for a in product(range(-2, 3), repeat=3) if dot(a, a) == 5)
    result = {}
    for kind, d, vs in [
        ("tetra", 5, tet),
        ("truncatedTetra", 9, tt),
        ("truncatedOcta", 6, octa),
    ]:
        a = vs[0]
        norm = d * d - 7 * dot(a, a)
        den = isqrt(norm)
        assert den * den == norm
        ns = [b for b in vs if d * d - 7 * dot(a, b) == 8 * norm]
        assert len(ns) == 3
        for bs in permutations(ns):
            key = tuple(
                Q(d * d - 7 * dot(bs[i], bs[j]), norm)
                for i, j in ((0, 1), (0, 2), (1, 2))
            )
            cols = [tuple(Q(i, den) for i in (*z, d)) for z in (a, *bs)]
            result.setdefault(key, (kind, inverse(list(zip(*cols)))))
    return result


def placement(tri, frames):
    key = tuple(64 - Q(7, 9) * dot(tri[i], tri[j]) for i, j in ((0, 1), (0, 2), (1, 2)))
    kind, source_inv = frames[key]
    cols = [(0, 0, 0, 1), *(tuple(Q(i, 3) for i in v) + (8,) for v in tri)]
    a = mult(list(zip(*cols)), source_inv)
    m, s = intmat(a)
    b, t = intmat(inverse(a))
    factors = [s * s, t * t, s * t]
    assert all(x.denominator == 1 for x in factors)
    return kind, m, b, tuple(map(int, factors))


def transport(tri, frames):
    kind, m, b, factors = placement(tri, frames)
    mat = lambda x: "#[" + ",".join("#[" + ",".join(map(str, r)) + "]" for r in x) + "]"
    return kind, "⟨matrix " + mat(m) + ",matrix " + mat(b) + "," + ",".join(
        str(int(x)) for x in factors
    ) + "⟩"


def emit():
    frames = solids()
    dest = HERE / "SolidCases"
    dest.mkdir(exist_ok=True)
    for c, caps in enumerate(CAPSETS):
        vs = coordinates(caps)
        kinds, placements = zip(
            *(transport([vs[j] for j in t], frames) for t in faces(vs))
        )
        dat = (
            f"""import FanCases.Case{c}
import SiteEdgeMetric
namespace Census.SiteSolids
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def palette{c} : Array Geometry.Kind := #["""
            + ",".join("." + k for k in kinds)
            + "]\n"
        )
        dat += (
            f"def matrices{c} : Array Projective.Placement := #["
            + ",\n".join(placements)
            + "]\n"
        )
        dat += f"""def setup{c} : Setup (Fin 56) := ⟨SiteFan.model{c},fun i => palette{c}[i.val]!,fun i => matrices{c}[i.val]!⟩
"""
        for name, statement in [
            ("forward", "forward"),
            ("backward", "backward"),
            ("products", "products"),
            ("seeds", "seeds"),
        ]:
            dat += f"theorem {name}{c} : (List.finRange 56).all (setup{c}.{statement}) = true := by decide +kernel\n"
        dat += f"""theorem inventory{c} : ([Geometry.Kind.tetra,.truncatedTetra,.truncatedOcta].map fun k =>\n    ((List.finRange 56).filter fun i => setup{c}.kind i == k).length) = [8,24,24] := by decide +kernel
theorem edges{c} : MetricCorners (certify setup{c} forward{c} backward{c} products{c} seeds{c}) :=
  metricRays _ SiteFan.cert{c} (by decide +kernel)
#print axioms edges{c}
theorem local{c} : Realized setup{c} := actualStar (F := setup{c}) SiteFan.cert{c}
  (certify setup{c} forward{c} backward{c} products{c} seeds{c})
#print axioms local{c}
end Census.SiteSolids
"""
        (dest / f"Case{c}.lean").write_text(dat)


if __name__ == "__main__":
    emit()
