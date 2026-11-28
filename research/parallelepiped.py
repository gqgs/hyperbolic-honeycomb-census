"""Symmetric parallelepipedal Coxeter chambers, cyclic diagram with opposite
nonadjacent faces. Tests equal-distance material seeds; not a uniform-cell proof.

For cyclic six-node Gram G with consecutive dot -c, opposite dot -(1+c),
the Fourier eigenvalues are -3c, 2, 0, 2+3c, 0, 2. Thus G has rank 4
and Lorentz signature (3,1,2). For alternating c,e, reorder by parity:
G=[[I,B],[B.T,I]], B circulant with entries -c,-d,-e. Nonconstant
Fourier modes have singular value sqrt(c*c+d*d+e*e-c*d-d*e-e*c)=1
when d=(c+e+sqrt(4-3(c-e)^2))/2. Constant mode has singular value
c+d+e>1, proving the required signature.
Chart interior is the normalized sum of normals.
"""
import itertools
import numpy as np
from regression import L, gram_factor
from chamber import vertices,histogram
for p,q in [(3,3),(3,4),(3,5),(3,6),(4,4),(4,5),(5,5),(6,6),(7,7),(8,8)]:
    c,e=np.cos(np.pi/p),np.cos(np.pi/q)
    d=(c+e+np.sqrt(4-3*(c-e)**2))/2
    G=np.eye(6)
    for i in range(6):
        G[i,(i+1)%6]=G[(i+1)%6,i]=-(c if i%2==0 else e)
        G[i,(i+3)%6]=-d
    N=gram_factor(G)
    assert np.allclose(N@L@N.T,G)
    if N[:,3].mean()<0:N[:,3]*=-1
    assert np.all(N[:,3]>0)
    o=np.array([0.,0.,0.,1.])
    V=vertices(N,o)
    h=histogram(V)
    A=N@L
    good=[]; rejected=[]
    for mask in range(1,64):
        r=np.array([(mask>>i)&1 for i in range(6)])
        x=np.linalg.lstsq(A,-r,rcond=None)[0]
        res=np.max(abs(A@x+r))
        if res>1e-9:
            rejected.append(res);continue
        norm=x@L@x
        if norm<-1e-9:
            good.append((mask,''.join(str(x) for x in r),round(2*np.arcsinh(1/np.sqrt(-norm)),9)))
    expected = [7,14,21,28,35,42,49,56,63] if (p,q)==(3,3) else [21,42,63]
    assert [m for m,_,_ in good]==expected
    assert min(rejected)>1e-3
    print((p,q),h,'material masks',good,'min rejected residual',min(rejected))
    if (p,q)==(3,3):
        # For compact chambers, local cells arise from the finite stabilizers
        # of chamber vertices. Record distinct orbit hull sizes and whether
        # all convex hull edges match the original seed edge length.
        from scipy.spatial import ConvexHull
        from regression import reflect
        from collections import Counter
        for mask in (7,21,63):
            r=np.array([(mask>>i)&1 for i in range(6)])
            seed=np.linalg.lstsq(A,-r,rcond=None)[0]
            seed/=np.sqrt(-seed@L@seed)
            length=2*np.arcsinh(-min(A@seed))
            counts=Counter()
            for v,kind,n,link in V:
                active=np.flatnonzero(abs(N[:,:3]@v-N[:,3])<1e-8)
                pts=[seed]
                for x in pts:
                    for i in active:
                        y=reflect(x,N[i])
                        if not any(np.linalg.norm(y-z)<1e-7 for z in pts):pts.append(y)
                    assert len(pts)<=48
                pts=np.array(pts); k=pts[:,:3]/pts[:,3,None]
                if np.linalg.matrix_rank(k-k.mean(axis=0),tol=1e-8)<3:continue
                hull=ConvexHull(k)
                # Merge coplanar triangles into polygonal faces.
                planes={}
                for simplex,eq in zip(hull.simplices,hull.equations):
                    key=tuple(np.round(eq,7));planes.setdefault(key,set()).update(simplex)
                poly=Counter(map(len,planes.values())); edges=set()
                for a,b in itertools.combinations(planes.values(),2):
                    ab=a&b
                    if len(ab)==2:edges.add(tuple(sorted(ab)))
                l=np.array([np.arccosh(-pts[i]@L@pts[j]) for i,j in edges])
                assert np.max(abs(l-length))<1e-7
                # Polygon faces must also be equiangular in the intrinsic metric.
                for face in planes.values():
                    pnum=len(face)
                    for i in face:
                        nn=[j for j in face if j!=i and tuple(sorted((i,j))) in edges]
                        assert len(nn)==2
                        u,w=[pts[j]+(pts[j]@L@pts[i])*pts[i] for j in nn]
                        dot=u@L@w/np.sqrt((u@L@u)*(w@L@w))
                        expected=1-2*np.cos(np.pi/pnum)**2/np.cosh(length/2)**2
                        assert abs(dot-expected)<1e-7
                counts[(len(pts), tuple(sorted(poly.items())))]+=1
            print('compact 3,3 seed',mask,'cell orbit hull signatures',dict(counts))
