"""Exact separators and fixed-face gallery words for developed flag pairs.

The separating form is nonnegative on source corner columns, nonpositive on
target columns and strictly signed off the common ranked face. The word is a
gallery of actual state/frame rows all fixing that face. No floating point
arithmetic or tolerance enters these tests.
"""

from collections import Counter
from functools import lru_cache, reduce
from itertools import combinations
from math import gcd

from one_cap_residues import dot, tangent_ray


def cross(a, b):
    return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])


def primitive(x):
    d = reduce(gcd,x)
    return tuple(v//d for v in x) if d else x


def neg(x):
    return tuple(-v for v in x)


@lru_cache(maxsize=100000)
def separating_normal(a,b):
    """Strictly separate two three-ray cones off their common face."""
    common = set(a).intersection(b)
    constraints = a + tuple(neg(ray) for ray in b)

    def sufficient(n):
        return all(dot(n,v)>0 for v in a if v not in common) and all(
            dot(n,v)<0 for v in b if v not in common) and all(dot(n,v)==0 for v in common)

    total = (0,0,0)
    for u,v in combinations(constraints,2):
        raw = cross(u,v)
        if raw == (0,0,0):
            continue
        if all(dot(raw,w)>=0 for w in constraints):
            normal = raw
        elif all(dot(raw,w)<=0 for w in constraints):
            normal = neg(raw)
        else:
            continue
        total = tuple(x+y for x,y in zip(total,primitive(normal)))
        if sufficient(total):
            return primitive(total)
    raise ValueError(f"No strict separating form for tangent rays {a} and {b}")


def pairs(component, *, sources=None, upper_only=True):
    """Yield (source id, target id, common rank mask, primitive covector, rank word).

    Default enumerates each unordered pair once. Passing an explicit source
    set with upper_only=False checks all directed pairs rooted in those rows.
    Self-pairs have the zero form and empty gallery.
    """
    rows, k = component.rows, component.omitted
    apex = rows[0].corners[k]
    rays = [tuple(tangent_ray(row.corners[r],apex) for r in range(4) if r!=k) for row in rows]
    for i in range(len(rows)) if sources is None else sources:
        a = rows[i]
        walks = {}
        for j in range(i if upper_only else 0,len(rows)):
            b = rows[j]
            mask = sum(1 << r for r in range(4) if a.corners[r] == b.corners[r])
            if mask not in walks:
                paths, frontier = {i:()}, [i]
                for v in frontier:
                    for r,t in enumerate(rows[v].next):
                        if not (mask >> r & 1) and t not in paths:
                            paths[t] = paths[v]+(r,)
                            frontier.append(t)
                walks[mask] = paths
            word = walks[mask].get(j)
            if word is None:
                raise ValueError(f"No face-fixing word between rows {i} and {j}")
            if i == j:
                yield i,j,mask,(0,0,0,0),word
                continue
            n = separating_normal(rays[i],rays[j])
            f = primitive((*(apex[3]*v for v in n),-dot(apex[:3],n)))
            for r in range(4):
                x, y = dot(f,a.corners[r]), dot(f,b.corners[r])
                if mask >> r & 1:
                    if x or y:
                        raise ValueError("A shared corner missed the separator")
                elif x <= 0 or y >= 0:
                    raise ValueError("The purported proper separation is non-strict")
            yield i,j,mask,f,word


def main():
    import argparse
    from one_cap_frames import frames
    from one_cap_residues import residues
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-pairs",action="store_true",
                        help="also check nonrepresentative sources instead of one source per state")
    args = parser.parse_args()
    C,N,M = frames()
    for e in range(2):
        count = Counter()
        for k in range(4):
            for component in residues(C,N,M,e,k):
                first = {}
                for i,row in enumerate(component.rows):
                    first.setdefault(row.state,i)
                selected = None if args.all_pairs else first.values()
                for i,j,mask,covector,word in pairs(component,sources=selected,upper_only=args.all_pairs):
                    count[k] += 1
        print(f"endpoint {e}: verified pair separators and galleries by rank {dict(count)}")


if __name__ == "__main__":
    main()
