"""Bounded research regression, separate from production Atlas.
Lorentz convention +++-. Clip finite Klein-chart segments only.
"""
import itertools
import numpy as np
L=np.diag([1.,1.,1.,-1.])
def dot(a,b): return a@L@b
def reflect(v,n): return v-2*dot(v,n)*n/dot(n,n)
def gram_factor(G):
    w,U=np.linalg.eigh(G)
    assert sum(w>1e-9)==3 and sum(w<-1e-9)==1
    ix=np.r_[np.flatnonzero(w>1e-9),np.flatnonzero(w<-1e-9)]
    return U[:,ix]*np.sqrt(abs(w[ix]))
def clip(p,q):
    # interval of finite affine chord lying in closed Klein ball
    d=q-p
    A=d@d; B=2*p@d; C=p@p-1
    if A<1e-20: return (0.,1.) if C<=0 else None
    D=B*B-4*A*C
    if D < -1e-12: return None
    s=np.sqrt(max(D,0))
    lo=max(0.,(-B-s)/(2*A)); hi=min(1.,(-B+s)/(2*A))
    return (lo,hi) if lo<=hi else None
def klein(v):
    assert abs(v[3])>1e-10
    return v[:3]/v[3]
phi=(1+np.sqrt(5))/2
u=np.array([np.roll([0,s,t*phi],k) for k in range(3) for s,t in itertools.product([-1,1],repeat=2)])
u/=np.linalg.norm(u,axis=1)[:,None]
d=1/np.sqrt(5); a=1/np.sqrt(1-d); b=np.sqrt(d/(1-d))
N=np.c_[a*u,np.full(12,b)]
G=N@L@N.T
w=np.linalg.eigvalsh(G)
assert (sum(w>1e-9),sum(w<-1e-9),sum(abs(w)<=1e-9))==(3,1,8)
A=N@L
valid=[]
for mask in range(1,4096):
    r=np.array([(mask>>i)&1 for i in range(12)])
    x=np.linalg.lstsq(A,-r,rcond=None)[0]
    if np.max(abs(A@x+r))<1e-9: valid.append(mask)
assert valid==[4095]
v=np.array([0.,0.,0.,1.])
neighbors=np.array([reflect(v,n) for n in N])
assert np.max(abs(np.einsum('ij,jk,ik->i',neighbors,L,neighbors)+1))<1e-9
lengths=np.arccosh(-neighbors@L@v)
assert np.max(abs(lengths-2*np.arcsinh(b)))<1e-9
print('Dodecahedral chamber: Gram signature (3,1,8); valid equal-distance masks:',valid,'degree',len(neighbors),'length',lengths[0])
for r in (5,6,7,8,12):
    G=np.eye(4)
    for i,m in enumerate([4,3,r]): G[i,i+1]=G[i+1,i]=-np.cos(np.pi/m)
    N=gram_factor(G)
    # primal cubic honeycomb vertices: three unringed mirrors, opposite mirror ringed.
    seed=np.linalg.solve(N@L,[-1.,0.,0.,0.])
    # choose time orientation for this chart
    if seed[3]<0: seed=-seed
    other=reflect(seed,N[0])
    norm=dot(seed,seed)
    c=clip(klein(seed),klein(other))
    assert c is not None
    print(f'{{4,3,{r}}}: vertex Lorentz norm {norm:.8f}, clipped interval {c}')
    if r<6:
        assert norm<0 and np.allclose(c,[0,1])
        assert abs(np.arccosh(-dot(seed,other)/(-norm))-lengths[0])<1e-9
    elif r==6: assert abs(norm)<1e-8 and np.allclose(c,[0,1])
    else: assert norm>0 and 0<c[0]<c[1]<1
assert clip(np.array([2.,0.,0.]),np.array([3.,0.,0.])) is None
assert np.allclose(clip(np.array([-2.,0.,0.]),np.array([2.,0.,0.])),[.25,.75])
assert np.allclose(clip(np.array([-2.,1.,0.]),np.array([2.,1.,0.])),[.5,.5])
print('All regressions passed.')
