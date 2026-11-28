"""Check the compact Coxeter truncated cube from {4,3,8}."""
import numpy as np
from collections import Counter,deque
from regression import L,dot,reflect,gram_factor
from polar import polar_endpoint,length
G=np.eye(4)
for i,m in enumerate([4,3,8]):G[i,i+1]=G[i+1,i]=-np.cos(np.pi/m)
N=gram_factor(G);v=np.linalg.solve(N@L,[-1.,0.,0.,0.])
# Finite cube symmetry: 0,1,2 generators. Keep oriented projective representatives.
def orbit(v,ns):
    V=[v]; q=deque([v])
    while q:
        u=q.popleft()
        for n in ns:
            w=reflect(u,n)
            if not any(np.linalg.norm(w-x)<1e-8 for x in V):V.append(w);q.append(w)
    return np.array(V)
V=orbit(v,N[:3]);assert len(V)==8
# Each original face is mirror 2's opposite plane under the cell group:
# plane through vertices of a square, enumerate 4 coplanar supporting vertices.
import itertools
E=[(i,j) for i,j in itertools.combinations(range(8),2) if abs(dot(V[i],V[j])-(dot(v,v)-2))<1e-8]
assert len(E)==12 and set(Counter(i for e in E for i in e).values())=={3}
F=[]
for ids in itertools.combinations(range(8),4):
    if sum(i in ids and j in ids for i,j in E)!=4:continue
    _,s,uh=np.linalg.svd(V[list(ids)]@L)
    n=uh[-1]; assert dot(n,n)>0
    n=n/np.sqrt(dot(n,n))
    x=V@L@n
    if np.max(x)>1e-8:n=-n;x=-x
    assert np.max(x)<1e-8
    F.append(n)
assert len(F)==6
# All polar truncation faces; orient halfspaces toward center of original cell.
P=np.vstack([F,V/np.sqrt(dot(v,v))])
X=np.array([polar_endpoint(V[i],V[j]) for a,b in E for i,j in ((a,b),(b,a))])
center=X.mean(axis=0)
P*=np.where(P@L@center>0,-1,1)[:,None]
assert np.max(X@L@P.T)<1e-7
inc=abs(X@L@P.T)<1e-7
assert sorted(inc.sum(axis=0))==[3]*8+[8]*6
assert set(inc.sum(axis=1))=={3}
edge=[(i,j) for i,j in itertools.combinations(range(24),2) if np.count_nonzero(inc[i]&inc[j])==2]
assert len(edge)==36 and set(Counter(i for e in edge for i in e).values())=={3}
assert np.allclose([length(X[i],X[j]) for i,j in edge],np.arccosh(1+np.sqrt(2)))
angles=[]
for i,j in edge:
    k,l=np.flatnonzero(inc[i]&inc[j]); angles.append(round(np.arccos(np.clip(-dot(P[k],P[l]),-1,1))/np.pi,9))
assert Counter(angles)=={.5:24,.25:12}
# Each face interior angle: polar triangles pi/4, original octagons pi/2.
print('Truncated cube: 24 vertices, 36 equal edges, 8 triangles and 6 octagons; dihedral fractions of pi',Counter(angles))
# Vertex-transitivity inherited from finite reflection group; original unoriented edge ends are a single orbit.
Y=orbit(X[0],N[:3]);assert len(Y)==24
assert all(any(np.linalg.norm(y-x)<1e-7 for x in X) for y in Y)
print('All 24 vertices are in one symmetry orbit. Compact Coxeter cell; reflection tessellation.')
