"""Audit the 56 Waterman empty spheres directly by a bounded integer search.

Run from any working directory with Python 3.12. The arithmetic search and its
height bound do not use reflections, descent, or the Lean nearest-site checker.
Prototype placements and the six link inputs come from the existing package.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import isqrt

from face_cases import keys_and_rows, solids
from audit_geometry import CAPSETS, coordinates, cross, dot, faces, sub


def shell_sites(maximum_time):
    for time in range(1, maximum_time + 1, 7):
        norm, remainder = divmod(time * time - 1, 7)
        assert remainder == 0
        radius = isqrt(norm)
        for a in range(-radius, radius + 1):
            radius_b = isqrt(norm - a * a)
            for b in range(-radius_b, radius_b + 1):
                rest = norm - a * a - b * b
                c = isqrt(rest)
                if c * c == rest:
                    yield a, b, c, time
                    if c:
                        yield a, b, -c, time


def integer_audit():
    pool, rows, _ = keys_and_rows((), solids())
    rays = coordinates(())
    facets = faces(rays)
    centers = []
    for row, facet in zip(rows, facets, strict=True):
        vertices = [pool[i] for i in row]
        x, y, z, time = map(sum, zip(*vertices))
        center = tuple(Fraction(t, time) for t in (x, y, z))
        a, b, c = (rays[i] for i in facet)
        normal = cross(sub(b, a), sub(c, a))
        assert center == tuple(Fraction(3 * n, dot(normal, a)) for n in normal)
        centers.append(center)
    assert len(set(centers)) == 56

    bounds = []
    for center in centers:
        speed = 7 * dot(center, center)
        assert 0 < speed < 1
        # A site tying or beating the root has (t-1)^2 <= speed*(t^2-1).
        # For t>1 this yields the bound below. The t=1 shell is always retained.
        upper = (1 + speed) / (1 - speed)
        bounds.append(upper.numerator // upper.denominator)

    sites = list(shell_sites(max(bounds)))
    shell_sizes = Counter(v[3] for v in sites)
    inventory = Counter()
    for center, bound, row in zip(centers, bounds, rows, strict=True):
        inside_or_tied = {
            v for v in sites if v[3] <= bound and v[3] - 7 * dot(center, v[:3]) <= 1
        }
        assert all(v[3] - 7 * dot(center, v[:3]) == 1 for v in inside_or_tied)
        assert inside_or_tied == {pool[i] for i in row}
        inventory[len(inside_or_tied)] += 1
    assert inventory == {4: 8, 12: 24, 24: 24}
    print("Complete height bound", max(bounds))
    print("Lattice sites by time", sorted(shell_sizes.items()))
    print("Center counts by number of nearest sites", sorted(inventory.items()))

    for case, caps in enumerate(CAPSETS):
        pts = coordinates(caps)
        separations = [
            (i, j, Fraction(576 - 7 * dot(pts[i], pts[j]), 9))
            for i, j in combinations(range(len(pts)), 2)
        ]
        first = next((entry for entry in separations if entry[2].denominator > 1), None)
        assert (first is None) == (case == 4)
        if first:
            i, j, cosine = first
            print(f"Link {case}, rays {i} and {j}, distance cosine {cosine}")
        else:
            print(f"Link {case}, all neighboring-site pair cosines integral")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    integer_audit()
