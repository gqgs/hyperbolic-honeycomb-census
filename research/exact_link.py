"""Exact finite-cell and vertex-link incidence certificate for the 111000 seed.
Mirror coordinates y are integers; reflection y -> y - y_i(2G)_i.
No floating-point comparisons or convex hull tolerances are used.
"""
from exact_candidate import G,P,r,corners
import sympy as S
from collections import Counter
from itertools import combinations
from fractions import Fraction as F
s=tuple(map(int,r))
M=[tuple(int(x) for x in 2*G[:,i]) for i in range(6)]
def refl(y,i):return tuple(a-y[i]*b for a,b in zip(y,M[i]))
def orbit(y,ids):
    seen={y}; queue=[y]
    for v in queue:
        for i in ids:
            w=refl(v,i)
            if w not in seen:seen.add(w);queue.append(w)
        assert len(seen)<=100
    return frozenset(seen)
# Integer scaled inverse form: cosh d = -y^T P z / (2/7).
Q=-S.Rational(7,2)*P
D=S.ilcm(*[x.q for x in Q]);A=[[int(D*Q[i,j]) for j in range(6)] for i in range(6)]
def cosh(y,z):
    return F(sum(y[i]*A[i][j]*z[j] for i in range(6) for j in range(6)),int(D))
def rankdiff(c):
    v=list(c);return S.Matrix([[a-b for a,b in zip(w,v[0])] for w in v[1:]]).rank()
base=[]
for ids,n in corners:
    c=orbit(s,ids)
    if rankdiff(c)==3:base.append(c)
assert Counter(map(len,base))=={4:2,12:2,24:1},Counter(map(len,base))
cells=set(base);queue=list(base)
for c in queue:
    for i in (3,4,5):
        new=frozenset(refl(v,i) for v in c)
        if new not in cells:cells.add(new);queue.append(new)
assert Counter(map(len,cells))=={4:8,12:24,24:24}
faces=[]; types=[]; neighbors=set()
for c in cells:
    assert s in c
    edges={tuple(sorted((u,v))) for u,v in combinations(c,2) if cosh(u,v)==8}
    assert min(cosh(u,v) for u,v in combinations(c,2))==8
    adj={u:{v for v in c if tuple(sorted((u,v))) in edges} for u in c}
    assert all(len(a)==3 for a in adj.values())
    # Connect consecutive edges at a vertex in a regular polygon using exact
    # tangent dot product. Coplanarity independently verified by rank.
    def tangent(u,v,w):return (64-cosh(v,w))/63
    polygons=set()
    for u in c:
        for v,w in combinations(adj[u],2):
            d=tangent(u,v,w); p={F(8,9):3,F(7,9):4,F(2,3):6}[d]
            path=[v,u,w]
            while len(path)<p:
                cand=[x for x in adj[path[-1]]-{path[-2]} if tangent(path[-1],path[-2],x)==d and x not in path and rankdiff(path+[x])==2]
                assert len(cand)==1,(len(c),p,path,cand)
                path.append(cand[0])
            assert path[0] in adj[path[-1]]
            assert tangent(path[-1],path[-2],path[0])==d and tangent(path[0],path[-1],path[1])==d
            face=frozenset(path)
            assert rankdiff(face)==2
            polygons.add(face)
    # The sites of each cell lie in one affine sphere plane. A face must
    # support the convex hull, not merely be a planar regular cycle.
    cc=list(c); coords=next(ii for ii in combinations(range(6),3) if S.Matrix([[w[i]-cc[0][i] for i in ii] for w in cc[1:]]).rank()==3)
    def det3(a,b,d):
        return a[0]*(b[1]*d[2]-b[2]*d[1])-a[1]*(b[0]*d[2]-b[2]*d[0])+a[2]*(b[0]*d[1]-b[1]*d[0])
    for face in polygons:
        a,b,d=list(face)[:3]
        delta=lambda x:tuple(x[i]-a[i] for i in coords)
        signs={det3(delta(b),delta(d),delta(x)) for x in c-face}
        assert signs and (min(signs)>0 or max(signs)<0)
    sig=Counter(map(len,polygons));assert sig=={4:{3:4},12:{3:4,6:4},24:{4:6,6:8}}[len(c)]
    assert all(sum(set(e)<=f for f in polygons)==2 for e in edges)
    link=tuple(sorted(adj[s]));faces.append(link);types.append(len(c));neighbors.update(link)
assert len(neighbors)==30 and len(set(faces))==56
link_edges=Counter(e for f in faces for e in combinations(f,2))
assert len(link_edges)==84 and all(n==2 for n in link_edges.values())
# Exact opposite-side test in tangent 3-space; choose any independent
# three coordinate rows (the tangent coordinates have dimension 3).
basis=S.Matrix([[v[i]-8*s[i] for v in neighbors] for i in range(6)])
rows=next(ids for ids in combinations(range(6),3) if basis[list(ids),:].rank()==3)
def det(u,v,w):return S.Matrix([[x[i]-8*s[i] for x in (u,v,w)] for i in rows]).det()
for u,v in link_edges:
    w,z=[next(iter(set(t)-{u,v})) for t in faces if u in t and v in t]
    assert det(u,v,w)*det(u,v,z)<0
print('exact cells',Counter(types),'link',len(neighbors),len(link_edges),len(faces),'all regular polygon cycles, exact opposite sides')
