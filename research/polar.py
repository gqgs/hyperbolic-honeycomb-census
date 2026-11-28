"""Polar truncation benchmark for regular hyperideal {4,3,r}.
Truncation is geometrically natural but does not automatically preserve uniformity.
"""
import numpy as np
from regression import L, dot, reflect, gram_factor
def unit(x):
    assert dot(x,x)<0
    return x/np.sqrt(-dot(x,x))*np.sign(x[3])
def polar_endpoint(v,w):
    x=w-dot(w,v)/dot(v,v)*v
    assert abs(dot(v,x))<1e-9
    return unit(x)
def length(x,y):return np.arccosh(max(1,-dot(x,y)))
for r in (7,8,9,12,24,96):
    G=np.eye(4)
    for i,m in enumerate([4,3,r]):G[i,i+1]=G[i+1,i]=-np.cos(np.pi/m)
    N=gram_factor(G)
    v=np.linalg.solve(N@L,[-1.,0.,0.,0.])
    w=reflect(v,N[0]); w2=reflect(w,N[1])
    assert dot(v,v)>0 and dot(v,w)<-dot(v,v)
    x=polar_endpoint(v,w); y=polar_endpoint(w,v); z=polar_endpoint(v,w2)
    old=length(x,y); new=length(x,z)
    print(f'{{4,3,{r}}}: original truncated edge {old:.8f}; polar-face edge {new:.8f}; ratio {old/new:.8f}')
    assert (abs(old-new)<1e-8)==(r==8)
