"""Exact compactness and seed arithmetic for cyclic 6-mirror (3,3)."""
from itertools import combinations
import sympy as S
G=S.eye(6)
for i in range(6):
    G[i,(i+1)%6]=G[(i+1)%6,i]=-S.Rational(1,2)
    G[i,(i+3)%6]=-S.Rational(3,2)
assert G.eigenvals()=={S.Rational(7,2):1,-S.Rational(3,2):1,S.Integer(2):2,S.Integer(0):2}
P=G.pinv();r=S.Matrix([-1,-1,-1,0,0,0])
assert G*P*r==r
assert (r.T*P*r)[0]==-S.Rational(2,7)
b=S.Matrix(6,1,S.symbols('b:6'));y=G*b
corners=[]
for ids in combinations(range(6),3):
    sol=S.linsolve([y[i] for i in ids]+[sum(y)+1],list(b))
    if sol is S.EmptySet:continue
    ys=y.subs(dict(zip(b,list(sol)[0])))
    if all(v.is_number for v in ys) and max(ys)<=0:
        corners.append((ids,(ys.T*P*ys)[0]))
assert len(corners)==8
assert all(n<0 for _,n in corners)
assert sorted(n for _,n in corners)==[-S.Rational(4,63)]*2+[-S.Rational(2,63)]*6
print('exact corners',corners,'cosh(edge)=8')
