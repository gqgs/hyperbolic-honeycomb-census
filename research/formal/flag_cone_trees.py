"""Exact binary subdivisions of signed octants into placed tangent cones."""
from collections import Counter
from functools import lru_cache
from itertools import product
from math import gcd

from flag_fan_audit import dot, normals, primitive, require, tangent


def octant_tree(normals_by_label):
    # Normalize comparisons on rays only, preserving their sign. Each recorded
    # subdivision is the exact linear identity a*u+b*v=d*m.
    cones=tuple(tuple(map(primitive,ns)) for ns in normals_by_label)
    @lru_cache(maxsize=None)
    def values(n,u):
        return dot(n,u)
    def solve(t,candidates):
        for j in candidates:
            if all(values(n,u)>=0 for n in cones[j] for u in t):
                return ("leaf",j)
        # A crossing plane must cut an edge. Prefer planes separating the
        # candidate cone interiors in this triangle, then small cut weights.
        walls={n for j in candidates for n in cones[j]}
        choices=[]
        for n in sorted(walls):
            d=[values(n,u) for u in t]
            if min(d)>=0 or max(d)<=0:
                continue
            counts=[0,0]
            for j in candidates:
                # All rays of cone j can be recovered by normal duality.
                ds=[values(n,u) for u in generators[j]]
                counts[0]+=min(ds)<0
                counts[1]+=max(ds)>0
            for k in range(3):
                x,y=d[k],d[(k+1)%3]
                if x*y<0:
                    g=gcd(x,y)
                    a,b=abs(y)//g,abs(x)//g
                    choices.append((max(counts),sum(counts),len([v for v in d if v]),a+b,n,k,a,b))
        if not choices:
            raise ValueError("positive-volume octant subcone has no covering target or crossing wall")
        _,_,_,_,n,k,a,b=min(choices)
        u,v,w=t[k:]+t[:k]
        raw=tuple(a*x+b*y for x,y in zip(u,v))
        m=primitive(raw)
        def child(tri):
            # Strictly negative on the whole open triangle excludes a target.
            keep=tuple(j for j in candidates if not any(
                all(values(z,u)<=0 for u in tri) and any(values(z,u)<0 for u in tri)
                for z in cones[j]))
            return solve(tri,keep)
        return ("cut",k,a,b,gcd(*raw),m,child((u,m,w)),child((m,v,w)))
    generators=[normals(ns) for ns in cones]
    trees={}
    for s in product((-1,1),repeat=3):
        t=tuple(tuple(sign*int(k==j) for j in range(3)) for k,sign in enumerate(s))
        initial=tuple(j for j,ns in enumerate(cones)
                      if not any(all(values(z,u)<=0 for u in t) for z in ns))
        trees[s]=solve(t,initial)
    return trees


def tree_shapes(t):
    if t[0]=="leaf":
        return 1,0
    (a,c),(b,d)=map(tree_shapes,t[-2:])
    return a+b,1+max(c,d)


def tree_for(c):
    slots=[k for k in range(4) if k!=c.omitted]
    p=c.rows[0].corners[c.omitted]
    ns=tuple(normals(tuple(tangent(p,r.corners[k]) for k in slots)) for r in c.rows)
    return octant_tree(ns)


if __name__=="__main__":
    from one_cap_frames import frames
    from one_cap_residues import residues
    from time import monotonic
    C,N,M=frames()
    for rank in (3,0,1,2):
        for c in residues(C,N,M,0,rank):
            start=monotonic()
            trees=tree_for(c)
            sizes,depths=zip(*(tree_shapes(t) for t in trees.values()))
            print(c.omitted,c.root,len(c.rows),sum(sizes),max(depths),round(monotonic()-start,3),flush=True)
