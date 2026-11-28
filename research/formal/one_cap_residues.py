"""Develop a finite three-rank residue from a state and homogeneous frame.

Matrices act on columns. The shift from the next prototype into the current
prototype multiplies the current frame on the right. Projectivization removes
a common positive factor only; the time entry fixes the future direction.
"""

from dataclasses import dataclass
from functools import lru_cache, reduce
from math import gcd


IDENTITY = tuple(tuple(int(i == j) for j in range(4)) for i in range(4))


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def primitive_vector(v):
    factor = reduce(gcd, v)
    if factor == 0 or v[3] <= 0:
        raise ValueError("Frame failed future material-point normalization")
    return tuple(x // factor for x in v)


@lru_cache(maxsize=None)
def product(a, b):
    """Return (primitive product, positive discarded integer multiplier)."""
    cols = tuple(zip(*b))
    raw = tuple(tuple(dot(row, col) for col in cols) for row in a)
    factor = reduce(gcd, (x for row in raw for x in row))
    if factor <= 0 or raw[3][3] <= 0:
        raise ValueError("Frame product failed future orientation")
    return tuple(tuple(x // factor for x in row) for row in raw), factor


def transform(m, point):
    return primitive_vector(tuple(dot(row, point) for row in m))


@dataclass(frozen=True)
class Row:
    state: int
    frame: tuple
    corners: tuple
    next: tuple


@dataclass(frozen=True)
class Component:
    root: int
    omitted: int
    rows: tuple


def residues(corners, nexts, shifts, endpoint, omitted):
    """Return all restricted state components. Each component starts in frame I.

    Row.next is indexed by absolute rank 0..3; its omitted-rank slot is an
    unused self-loop. RankTable only consumes slots r different from omitted.
    """
    remaining = set(range(len(corners)))
    components = []
    while remaining:
        root = min(remaining)
        frontier = [(root, IDENTITY)]
        index = {frontier[0]: 0}
        rows = []
        center = corners[root][omitted]
        for state, frame in frontier:
            images = tuple(transform(frame, p) for p in corners[state])
            if images[omitted] != tuple(center):
                raise ValueError("Developed residue moved its center")
            following = []
            for rank in range(4):
                if rank == omitted:
                    following.append(len(rows))
                    continue
                mat, _ = product(frame, shifts[endpoint][state][rank])
                nxt = nexts[endpoint][state][rank], mat
                if nxt not in index:
                    index[nxt] = len(frontier)
                    frontier.append(nxt)
                following.append(index[nxt])
            rows.append(Row(state, frame, images, tuple(following)))
        component = Component(root, omitted, tuple(rows))
        states = {x.state for x in rows}
        if not states <= remaining:
            raise ValueError("Distinct restricted components overlap on states")
        remaining -= states
        for a, row in enumerate(rows):
            for r, b in enumerate(row.next):
                peer = rows[b]
                if peer.next[r] != a:
                    raise ValueError("Reversing a panel step failed")
                if r != omitted and any(peer.corners[j] != row.corners[j] for j in range(4) if j != r):
                    raise ValueError("Three rank-labelled facets did not agree at a crossing")
        components.append(component)
    return components


def determinant(a, b, c):
    return (a[0] * (b[1]*c[2] - b[2]*c[1])
            + a[1] * (b[2]*c[0] - b[0]*c[2])
            + a[2] * (b[0]*c[1] - b[1]*c[0]))


def tangent_ray(point, apex):
    raw = tuple(point[j]*apex[3] - apex[j]*point[3] for j in range(3))
    divisor = reduce(gcd, raw)
    if divisor <= 0:
        raise ValueError("Zero edge direction")
    return tuple(x // divisor for x in raw)


def winding(component):
    """Certify multiplicity one in the tangent sphere and every ray's transverse circle.

    Finite matched edges with opposite incident sides imply that the generic
    spherical multiplicity is unchanged when a path crosses one edge away
    from the finite set of vertices. A generic test direction therefore
    determines it. The same exact test around each ray rules out a wrapped
    planar fan. Connected transverse cycles identify actual shared edges.
    """
    from collections import defaultdict
    from itertools import count

    k = component.omitted
    ranks = [r for r in range(4) if r != k]
    apex = component.rows[0].corners[k]
    triangles, edges, by_ray = [], defaultdict(list), defaultdict(list)
    for i, row in enumerate(component.rows):
        triangle = tuple(tangent_ray(row.corners[r], apex) for r in ranks)
        if determinant(*triangle) == 0:
            raise ValueError("A star triangle is degenerate")
        triangles.append(triangle)
        for j in range(3):
            ray, a, b = triangle[j], triangle[(j+1)%3], triangle[(j+2)%3]
            edges[tuple(sorted((a,b)))].append((i, ranks[j], ray))
            by_ray[ray].append((i,a,b))
    for (a,b), entries in edges.items():
        if len(entries) != 2:
            raise ValueError("Geometric edge lacks exactly two incident triangles")
        (i,r,v), (j,s,w) = entries
        if r != s or component.rows[i].next[r] != j or component.rows[j].next[s] != i:
            raise ValueError("Geometric and labelled edge gluings differ")
        if determinant(a,b,v) * determinant(a,b,w) >= 0:
            raise ValueError("Incident flags failed the opposite-side test")
    # Each edge forbids at most two integer moment-curve directions.
    test = next((1,t,t*t) for t in count(1) if all(determinant(a,b,(1,t,t*t)) for a,b in edges))
    multiplicity = sum(all(determinant(v[i],v[(i+1)%3],test)*determinant(*v)>0
                           for i in range(3)) for v in triangles)
    if multiplicity != 1:
        raise ValueError(f"Generic spherical multiplicity is {multiplicity}")
    for ray, ring in by_ray.items():
        # At ray, the two bounding rays in the plane R^3 / R*ray span a
        # pointed cone, and test projects strictly away from every boundary.
        hits = 0
        for i,a,b in ring:
            orientation = determinant(ray,a,b)
            hits += determinant(ray,a,test)*orientation>0 and determinant(ray,test,b)*orientation>0
        if hits != 1:
            raise ValueError(f"Transverse winding is {hits}")
        neighbors = {i: (component.rows[i].next[ranks[(triangles[i].index(ray)+1)%3]],
                         component.rows[i].next[ranks[(triangles[i].index(ray)+2)%3]])
                     for i,_,_ in ring}
        reached, frontier = {ring[0][0]}, [ring[0][0]]
        for i in frontier:
            for j in neighbors[i]:
                if j not in reached:
                    reached.add(j)
                    frontier.append(j)
        if reached != neighbors.keys():
            raise ValueError("The transverse gallery is disconnected")
    if len(by_ray)-len(edges)+len(triangles) != 2:
        raise ValueError("The combinatorial sphere has wrong Euler characteristic")
    return len(by_ray), len(edges), len(triangles), test


def main():
    from one_cap_frames import frames
    corners, nexts, shifts = frames()
    for e in range(len(nexts)):
        for k in range(4):
            cs = residues(corners, nexts, shifts, e, k)
            for component in cs:
                winding(component)
            print(e, k, [(c.root, len(c.rows)) for c in cs])


if __name__ == "__main__":
    main()
