"""Exact relative frame words for the two full-group one-cap endpoints.

Frames act on column (x,y,z,t) with Lorentz form t²−7(x²+y²+z²).
The right shift transports the next canonical tetrahedron into the current
frame.  No search for a global site orbit is used.
"""
import argparse
import json
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import gcd, lcm
from pathlib import Path

from generate import Geometry, Problem, CAPSETS, HERE, ROOT, packed
from audit_geometry import dot, cross


def primitive(values):
    values = tuple(map(F, values))
    d = lcm(*(x.denominator for x in values))
    z = tuple(int(d*x) for x in values)
    g = gcd(*z)
    if not g:
        raise ValueError("zero projective vector")
    return tuple(x//g for x in z)


def mat(a):
    return tuple(tuple(r) for r in a)


def mul(a,b):
    return mat([dot(r,c) for c in zip(*b)] for r in a)


def inverse(a):
    n = len(a)
    rows = [list(map(F,r))+[F(i==j) for j in range(n)] for i,r in enumerate(a)]
    for j in range(n):
        k = next(i for i in range(j,n) if rows[i][j])
        rows[j],rows[k] = rows[k],rows[j]
        d=rows[j][j]
        rows[j]=[v/d for v in rows[j]]
        for i in range(n):
            if i!=j:
                d=rows[i][j]
                rows[i]=[v-d*w for v,w in zip(rows[i],rows[j])]
    return mat(r[n:] for r in rows)


def imat(a):
    z=primitive(v for row in a for v in row)
    n=len(a)
    return mat(z[n*i:n*(i+1)] for i in range(n))


def origin_frame(src, dst):
    # src,dst list ordered spatial ray rows. Construct the unique O(3) map.
    b=mul(mat(zip(*dst)),inverse(mat(zip(*src))))
    assert mul(mat(zip(*b)),b)==tuple(tuple(int(i==j) for j in range(3)) for i in range(3))
    return mat([tuple(r)+(0,) for r in b]+[(0,0,0,1)])


def bisector(ray):
    return mat([tuple(9*int(i==j)-ray[i]*ray[j] for j in range(3))+(3*ray[i],)
                for i in range(3)]+[tuple(-21*v for v in ray)+(72,)])


def corners_for(points):
    a,b,c=points
    center=tuple(3*sum(r) for r in inverse(points))
    return ((0,0,0,1),primitive((*a,27)),
            primitive((*[3*(v+w) for v,w in zip(a,b)],81+dot(a,b))),
            primitive((*center,1)))


@lru_cache(maxsize=1)
def frames():
    geo=Geometry(CAPSETS[0])
    p=Problem(geo,geo.group)
    assert len(p.reps)==56
    ray=lambda f: tuple(geo.pts[j] for j in geo.flags[f])
    reps=tuple(map(ray,p.reps))
    corners=tuple(map(corners_for,reps))
    eps=json.loads((ROOT/'census_audit_fixture.json').read_text())['endpoints']
    Ns=[]; Ms=[]
    for end in eps:
        ns=mat(tuple(w[q] for w in (end,p.s1,p.s2,p.s3)) for q in range(56))
        shifts=[]
        for q,(a,b,c) in enumerate(reps):
            f=p.reps[q]
            actual=[f,geo.s1[f],geo.s2[f],geo.s3[f]]
            row=[]
            for r,n in enumerate(ns[q]):
                g=origin_frame(reps[n],ray(actual[r]))
                if r==0:
                    g=mul(bisector(a),g)
                m=imat(g)
                assert m[3][3]>0
                row.append(m)
            shifts.append(tuple(row))
        shifts=tuple(shifts)
        for q in range(56):
            dual=dual_for(corners[q])[0]
            for r,n in enumerate(ns[q]):
                m=shifts[q][r]
                assert ns[n][r]==q
                assert imat(mul(m,shifts[n][r]))==tuple(tuple(int(i==j) for j in range(4)) for i in range(4))
                for j,v in enumerate(corners[n]):
                    w=tuple(dot(y,v) for y in m)
                    assert w[3]>0
                    if j!=r:
                        assert primitive(w)==corners[q][j]
                    else:
                        assert dot(dual[r],w)<0
        Ns.append(ns);Ms.append(shifts)
    return corners,tuple(Ns),tuple(Ms)


def dual_for(corners):
    W=mat(zip(*corners))
    adj=imat(inverse(W))
    D=mul(adj,W)[0][0]
    if D<0:
        adj=mat(tuple(-a for a in r) for r in adj)
        D=-D
    return adj,D

def render():
    C,N,M=frames()
    matrices=sorted({a for rows in M for row in rows for a in row})
    index={m:i for i,m in enumerate(matrices)}
    num=lambda x: f"({x})" if x<0 else str(x)
    arr=lambda xs: "#["+','.join(map(str,xs))+"]"
    vec=lambda x: "four "+" ".join(map(num,x))
    matrix=lambda m: "matrix "+arr(arr(num(k) for k in rr) for rr in m)
    lines=["import EndpointRegister","import FourCapPrimalOrbit","",
           "-- Generated from the one-cap physical stars by one_cap_frames.py.",
           "namespace Census.OneCap","open Projective SiteSolids","set_option maxRecDepth 50000","set_option maxHeartbeats 0","",
           "def cornerRows : Array (Array Z4) := #[\n  "+
           ",\n  ".join(arr(vec(v) for v in row) for row in C)+"]",
           "def corners (q : Fin 56) (j : Fin 4) : Z4 := (cornerRows[q.val]!)[j.val]!",
           "def dualRows : Array M4 := #[\n  "+",\n  ".join(matrix(dual_for(x)[0]) for x in C)+"]",
           "def adjoint (q : Fin 56) : M4 := dualRows[q.val]!",
           "def factor (q : Fin 56) : Int := ("+arr(dual_for(x)[1] for x in C)+" : Array Int)[q.val]!",
           "def pool : Array M4 := #[\n  "+",\n  ".join(map(matrix,matrices))+"]",
           "def forward (i : Fin 14) : M4 := pool[i.val]!",
           ]
    revs=[];scales=[];prods=[]
    for m in matrices:
        rev=imat(inverse(m))
        revs.append(index[rev]);prods.append(mul(m,rev)[0][0])
        scales.append(sum((1 if j==3 else -7)*m[j][3]**2 for j in range(4)))
    lines+=["def rev (i : Fin 14) : Fin 14 := ("+arr(revs)+" : Array (Fin 14))[i.val]!",
            "def simFactor (i : Fin 14) : Int := ("+arr(scales)+" : Array Int)[i.val]!",
            "def prodFactor (i : Fin 14) : Int := ("+arr(prods)+" : Array Int)[i.val]!",
            "def placement (i : Fin 14) : Placement :=",
            "  ⟨forward i,forward (rev i),simFactor i,simFactor (rev i),prodFactor i⟩"]
    for name,sets,n,convert in [('next',N,56,lambda x:x),('index',M,14,lambda x:index[x])]:
        for e,rows in enumerate(sets):
            lines+=['def '+name+str(e)+' : Array (Fin '+str(n)+') := '+arr(convert(m) for row in rows for m in row)]
        lines+=['def '+name+' (e : Fin 2) (q : Fin 56) (r : Fin 4) : Fin '+str(n)+' :=',
                '  (if e=0 then '+name+'0 else '+name+'1)[4*q.val+r.val]!']
    words=json.loads((ROOT/'census_audit_fixture.json').read_text())['endpoints']
    lines+=['def endpoint (e : Fin 2) : Nat := if e=0 then '+str(packed(words[0]))+' else '+str(packed(words[1])),
            'def shiftMat (e : Fin 2) (q : Fin 56) (r : Fin 4) := forward (index e q r)',
            'end Census.OneCap','']
    return '\n'.join(lines)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check',action='store_true')
    args=parser.parse_args()
    target=Path(__file__).with_name('OneCapData.lean')
    out=render()
    if args.check:
        if target.read_text()!=out: raise SystemExit('OneCapData.lean differs from generated data')
        print('Matched OneCapData.lean')
    else: target.write_text(out)
