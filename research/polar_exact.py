"""Analytical polar-truncation edge equality for finite regular-cell {p,q,r}."""
import numpy as np
from math import cos,pi,sqrt,acos
# v=(dual to facet 0), <v,n0>=-1. n=<v,v>=(G^-1)00.
# For hyperideal adjacent v,w=v+2n0, d=<v,w>=n-2.
# cosh length between polar endpoints = 2/n-1.
# cosh length between adjacent points on one polar cut =
# 1 + 2*cos(pi/p)^2*n/(1-n).
# Equality reduces to (1-n)^2 = cos(pi/p)^2*n^2, i.e. n=1/(1+cos(pi/p)).
# Check algebra: (2/n-2)*(1-n)=2*a*a*n.
for p,q in [(3,3),(4,3),(3,4),(5,3),(3,5)]:
    a,b=cos(pi/p),cos(pi/q)
    n=1/(1+a)
    # n=(1-b²-c²)/((1-a²)*(1-c²)-b²)
    # Rearrange, with s=1-c²:
    s=b*b*(1-n)/(1-n*(1-a*a))
    c=sqrt(1-s);r=pi/acos(c)
    print(f'{{{p},{q},r}} exact equality at r={r:.12f}, n={n:.12f}, length={np.arccosh(2/n-1):.12f}')
    G=np.eye(4)
    for i,m in enumerate([a,b,c]):G[i,i+1]=G[i+1,i]=-m
    assert np.allclose(np.linalg.inv(G)[0,0],n)
    assert np.allclose(2/n-1,1+2*a*a*n/(1-n))
