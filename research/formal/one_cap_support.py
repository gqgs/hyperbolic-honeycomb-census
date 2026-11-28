"""Find a regular support function for an actual three-rank tangent fan."""
from fractions import Fraction
from one_cap_residues import determinant, tangent_ray
from one_cap_residue_pairs import cross, dot
from one_cap_bulk import components


def vector(a, b, c, h):
    d = determinant(a, b, c)
    numer = tuple(sum(x*y for x,y in zip(row,h)) for row in zip(cross(b,c),cross(c,a),cross(a,b)))
    return tuple(Fraction(x,d) for x in numer)


def fan(comp):
    k = comp.omitted
    ranked = [r for r in range(4) if r != k]
    apex = comp.rows[0].corners[k]
    triangles = [tuple(tangent_ray(row.corners[r],apex) for r in ranked) for row in comp.rows]
    rays = sorted(set().union(*map(set,triangles)))
    return ranked,triangles,rays


def scores(comp,hs):
    _,triangles,rays=fan(comp)
    if len(rays) != len(hs) or any(type(height) is not int for height in hs):
        raise ValueError("Every primitive ray needs one integer support height")
    lookup=dict(zip(rays,hs))
    slopes=[vector(*tri,[lookup[r] for r in tri]) for tri in triangles]
    for f,tri in enumerate(triangles):
        for r in rays:
            ev=dot(slopes[f],r)
            if (ev == lookup[r]) != (r in tri) or ev>lookup[r]:
                return None
    return slopes


def find(comp):
    import numpy as np
    from scipy.optimize import linprog
    ranked,triangles,rays=fan(comp)
    ri={v:i for i,v in enumerate(rays)}
    M=[]
    for i,tri in enumerate(triangles):
        for j,r in enumerate(ranked):
            neighbor=triangles[comp.rows[i].next[r]][j]
            # The next row changes only rank r.
            d=determinant(*tri)
            cof=[determinant(*(neighbor if h==s else v for h,v in enumerate(tri))) for s in range(3)]
            z=[0]*len(rays)
            for s in range(3):
                z[ri[tri[s]]] += cof[s]*(1 if d>0 else -1)
            z[ri[neighbor]] -= abs(d)
            M.append(z)
    sol=linprog(np.zeros(len(rays)),A_ub=np.array(M),b_ub=-np.ones(len(M)),
                bounds=[(None,None)]*len(rays),method="highs")
    if not sol.success: return None
    for power in (2,4,6,8,12):
        hs=[round(x*10**power) for x in sol.x]
        if scores(comp,hs) is not None:
            return hs
    return None


if __name__=="__main__":
    import json,sys
    result=[]
    for b,(e,k,s,c) in enumerate(components()):
        hs=find(c)
        print(b,e,k,len(c.rows),("ok",max(map(abs,hs))) if hs else "FAIL",flush=True)
        result.append(hs)
    if len(sys.argv)>1:
        from pathlib import Path
        Path(sys.argv[1]).write_text(json.dumps(result,separators=(",",":"))+"\n")
