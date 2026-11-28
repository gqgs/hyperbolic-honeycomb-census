"""Bounded dual honeycomb graph comparison and rank-two square incidence."""
import itertools
import numpy as np
from regression import L, dot, gram_factor, u, a, b
dodeca_normals=np.c_[a*u,np.full(12,b)]
from octahedron import N as octa_normals
def refl(n):return np.eye(4)-2*np.outer(n,L@n)/dot(n,n)
def key(v):return tuple(np.round(v,7))
def stabilizer_orbit(v,gens):
    todo=[(v,np.eye(4))];found={key(v):np.eye(4)}
    for p,R in todo:
        for S in gens:
            q=S@p
            if key(q) not in found:
                found[key(q)]=S@R;todo.append((q,S@R))
    return todo
def tetra(p,q,r):
    G=np.eye(4)
    for i,m in enumerate([p,q,r]):G[i,i+1]=G[i+1,i]=-np.cos(np.pi/m)
    N=gram_factor(G);v=np.linalg.solve(N@L,[-1.,0.,0.,0.])
    v/=np.sqrt(-dot(v,v))
    if v[3]<0:v=-v
    M=[refl(n) for n in N]
    # Stabilizer of seed acts transitively on its neighbors.
    orbit=stabilizer_orbit(M[0]@v,M[1:])
    return v,[R@M[0] for _,R in orbit]
def bfs(v,gens,depth):
    seen={key(v):(0,np.eye(4),0)};front=[key(v)];levels=[1];adj=[]
    for d in range(depth):
        next_front=[]
        for k in front:
            _,R,i=seen[k]
            for S in gens:
                T=R@S;p=T@v;h=key(p)
                if h not in seen:
                    seen[h]=(d+1,T,len(seen));next_front.append(h)
                adj.append(tuple(sorted((i,seen[h][2]))))
        front=next_front;levels.append(len(front))
    return levels,seen,set(adj)
def local_square_test(N,v):
    G=N@L@N.T;M=[refl(n) for n in N]
    pairs=[(i,j) for i,j in itertools.combinations(range(len(N)),2) if abs(G[i,j])<1e-9]
    edge_count=0;vertices=[]
    for i,j in pairs:
        assert np.allclose(M[i]@M[j],M[j]@M[i])
        p=[v,M[i]@v,M[i]@M[j]@v,M[j]@v]
        assert len({key(x) for x in p})==4
        lengths=[np.arccosh(-dot(p[k],p[(k+1)%4])) for k in range(4)]
        assert np.ptp(lengths)<1e-9
        # actual planar quadrilateral in H³: ambient span at most 3.
        assert np.linalg.matrix_rank(p,tol=1e-8)==3
        vertices.append(key(p[2]))
    assert len(set(vertices))==len(vertices)
    return len(pairs)
for N,symbol,degree,faces in [(dodeca_normals,(4,3,5),12,30),(octa_normals,(4,4,3),8,12)]:
    v=np.array([0,0,0,1.]);G=[refl(n) for n in N]
    v2,G2=tetra(*symbol)
    print("candidate",symbol,len(G),len(G2),flush=True)
    assert len(G)==len(G2)==degree
    A=np.array([g@v for g in G]);B=np.array([g@v2 for g in G2])
    assert np.allclose(np.sort((A@L@A.T).ravel()),np.sort((B@L@B.T).ravel()))
    l,a,e=bfs(v,G,4);m,b,f=bfs(v2,G2,4)
    assert l==m
    # Same finite neighborhood graph degree distribution, not global graph isomorphism theorem.
    da=np.bincount(np.array(list(e)).ravel(),minlength=len(a))
    db=np.bincount(np.array(list(f)).ravel(),minlength=len(b))
    assert np.array_equal(np.sort(da),np.sort(db))
    assert local_square_test(N,v)==faces
    print(symbol,'degree',degree,'BFS shells',l,'edges',len(e),'incident square faces',faces)
