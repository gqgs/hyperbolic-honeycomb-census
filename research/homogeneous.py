"""Projective clipping on oriented rays, including endpoints outside the Klein chart.

The positive cone of the two oriented vertex lifts defines an edge.  Restrict
the interpolated lift to future causal points, without dividing by time first.
This is not a general polygon/cell clipper.
"""
import numpy as np
from regression import L, dot, reflect, gram_factor

def clip_future(v,w,eps=1e-10):
    v,w=np.asarray(v,float),np.asarray(w,float)
    d=w-v
    A=dot(d,d); B=2*dot(v,d); C=dot(v,v)
    cuts=[0.,1.]
    if abs(A)>eps:
        D=B*B-4*A*C
        if D>=-eps:
            D=max(D,0.)
            cuts.extend(x for x in ((-B-np.sqrt(D))/(2*A),(-B+np.sqrt(D))/(2*A)) if 0<x<1)
    elif abs(B)>eps:
        x=-C/B
        if 0<x<1: cuts.append(x)
    if abs(d[3])>eps:
        x=-v[3]/d[3]
        if 0<x<1: cuts.append(x)
    cuts=sorted(set(cuts))
    ok=lambda x: (v+x*d)[3]>eps and dot(v+x*d,v+x*d)<=eps
    intervals=[(a,b) for a,b in zip(cuts,cuts[1:]) if ok((a+b)/2)]
    points=[(x,x) for x in cuts if ok(x)]
    all_intervals=sorted(intervals+points)
    if not all_intervals: return None
    # Future cone is convex; nonempty intersection is a single interval.
    lo,hi=all_intervals[0]
    for a,b in all_intervals[1:]:
        assert a<=hi+eps
        hi=max(hi,b)
    return lo,hi

def boost(direction,rapidity):
    u=direction/np.linalg.norm(direction)
    c,s=np.cosh(rapidity),np.sinh(rapidity)
    M=np.eye(4); M[:3,:3]+=(c-1)*np.outer(u,u)
    M[:3,3]=M[3,:3]=s*u; M[3,3]=c
    assert np.allclose(M.T@L@M,L)
    return M

rng=np.random.default_rng(20261127)
cross=0; count=0
for r in (5,6,7,8,12,100):
    G=np.eye(4)
    for i,m in enumerate([4,3,r]): G[i,i+1]=G[i+1,i]=-np.cos(np.pi/m)
    N=gram_factor(G)
    v=np.linalg.solve(N@L,[-1.,0.,0.,0.])
    if v[3]<0: v=-v
    w=reflect(v,N[0])
    base=clip_future(v,w)
    assert base is not None
    for _ in range(1000):
        M=boost(rng.normal(size=3),rng.uniform(-3,3))
        x,y=M@v,M@w
        cross+=int(x[3]*y[3]<0)
        assert np.allclose(clip_future(x,y),base,atol=2e-9)
        count+=1
assert cross>0
assert clip_future([2,0,0,1],[3,0,0,1]) is None
assert np.allclose(clip_future([-2,1,0,1],[2,1,0,1]),(.5,.5))
assert clip_future([0,0,0,-1],[0,0,0,-2]) is None
print(f'{count} random Lorentz boost tests, {cross} edges crossing affine chart infinity, passed')
