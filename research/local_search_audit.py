"""Audit the local search using a U anchor and an independent sphere solver.

The boundary DFS and its incidence bookkeeping are shared with the original
search. Geometry is recalculated using fractions, then cross-checked against
homogeneous integer coordinates before any branch can be discarded.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations
from math import lcm
from exact_link_enumeration import Search, normalized, support_plane, third_vertex, OPTIONS
from octant_regluings import regluings
from waterman_link_certificate import cross, dot, other_side, sub

# Positive orientation, with the apex last. Short edge first.
ANCHOR=((2,2,1),(2,1,2),(3,0,0))
SHAPES=((8,8,8),(6,6,8),(6,6,7))


def homogeneous(v):
    d=lcm(*(x.denominator for x in v))
    return normalized(*(int(t*d) for t in v),d)


@lru_cache(None)
def cartesian(v):
    return tuple(F(t,v[3]) for t in v[:3])


@lru_cache(None)
def checked_geometry(a,b,g):
    x,y=cartesian(a),cartesian(b)
    assert dot(x,y)==g
    # -x cross y is on the negative side, opposite the requested new tile.
    witness=tuple(-t for t in cross(x,y))
    alternatives={(i,h,k) for i,shape in enumerate(SHAPES)
                  for side,h,k in permutations(shape) if side==g}
    assert alternatives==set(OPTIONS[g])
    for i,h,k in alternatives:
        z=other_side(x,y,h,k,witness)
        c=homogeneous(z)
        assert c==third_vertex(a,b,g,h,k,i)
        n=cross(sub(y,x),sub(z,x))
        H=dot(n,x)
        assert H>0
        plane=support_plane(a,b,c)
        assert all(n[j]*plane[3]==H*plane[j] for j in range(3))


class Audit(Search):
    def __init__(self):
        super().__init__(reverse=True)
        self.remove_last()
        self.add((*map(homogeneous,ANCHOR),8,6,6,1))

    def candidates(self,a,b,g):
        checked_geometry(a,b,g)
        return super().candidates(a,b,g)


def frame_signature(faces,anchor):
    projections={v:tuple(dot(v,a) for a in anchor) for v in set().union(*faces)}
    return frozenset(tuple(sorted(projections[v] for v in face)) for face in faces)


if __name__=='__main__':
    audit=Audit()
    audit.walk()
    actual={}
    for sig,hist in audit.solutions.items():
        faces=[tuple(map(cartesian,t)) for t in sig]
        actual[frame_signature(faces,ANCHOR)]=hist
    expected={}
    for hist,(faces,_) in regluings().items():
        for f in faces:
            for a,b,c in permutations(f):
                if (dot(a,b),dot(a,c),dot(b,c))==(8,6,6):
                    key=frame_signature(faces,(a,b,c))
                    assert expected.setdefault(key,hist)==hist
    assert expected==actual and len(actual)==len(audit.solutions)
    print(audit.states,'states;',len(actual),'U-anchored face sets.')
    print(dict(sorted(Counter(actual.values()).items(),reverse=True)))
    print(checked_geometry.cache_info().misses,'oriented boundary geometries checked.')
