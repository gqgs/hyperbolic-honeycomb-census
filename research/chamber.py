"""Klein polyhedron vertex enumeration and local link diagnostics.
This bounded-polyhedron test is not a general finite-volume classification."""
import itertools
import numpy as np
from regression import L, gram_factor
from regression import u, a, b

def vertices(N, interior, tol=1e-8):
    assert np.max(N@L@interior)<-tol, "not strictly inside"
    assert np.allclose(np.diag(N@L@N.T),1)
    A=N[:,:3]; B=N[:,3]
    out=[]
    for ids in itertools.combinations(range(len(N)),3):
        M=A[list(ids)]
        if abs(np.linalg.det(M))<tol:continue
        p=np.linalg.solve(M,B[list(ids)])
        if np.max(A@p-B)>tol:continue
        if any(np.linalg.norm(p-q[0])<tol for q in out):continue
        active=np.flatnonzero(abs(A@p-B)<tol)
        kind='ideal' if abs(p@p-1)<tol else 'material' if p@p<1 else 'hyperideal'
        G=N[active]@L@N[active].T
        eig=np.linalg.eigvalsh(G)
        link=(sum(eig>tol),sum(eig<-tol),sum(abs(eig)<=tol))
        out.append((p,kind,len(active),link))
    return out

def histogram(v):
    from collections import Counter
    return dict(Counter((k,n,l) for p,k,n,l in v))

N=np.c_[a*u,np.full(12,b)]
o=np.array([0.,0.,0.,1.])
v=vertices(N,o)
assert histogram(v)=={('material',3,(3,0,0)):20}
print('dodecahedron',histogram(v))
M=np.array([(*s,1) for s in itertools.product([-1,1],repeat=3)])/np.sqrt(2)
v=vertices(M,o)
assert histogram(v)=={('ideal',4,(2,0,2)):6}
print('octahedron',histogram(v))
for normals in (N,M):
    # opposite mirror reversal must reject the known center.
    bad=normals.copy();bad[0]*=-1
    try:vertices(bad,o)
    except AssertionError: pass
    else:raise AssertionError('flipped halfspace accepted')
    # bounded affine polytope in this chart: opposite normal pairs span R3.
    assert np.linalg.matrix_rank(normals[:,:3])==3
    assert all(any(np.allclose(-n,m) for m in normals[:,:3]) for n in normals[:,:3])
print('All finite/ideal vertex regressions passed.')
