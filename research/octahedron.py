"""Independent non-simplex ideal chamber regression."""
import itertools
import numpy as np
from regression import L, dot, reflect, gram_factor
N=np.array([(*s,1) for s in itertools.product([-1,1],repeat=3)])/np.sqrt(2)
G=N@L@N.T
w=np.linalg.eigvalsh(G)
assert (sum(w>1e-9),sum(w<-1e-9),sum(abs(w)<=1e-9))==(3,1,4)
A=N@L
assert np.allclose(A.T@A,4*np.eye(4))
valid={}
for mask in range(1,256):
    r=np.array([(mask>>i)&1 for i in range(8)])
    x=-A.T@r/4
    if np.max(abs(A@x+r))<1e-9:valid[mask]=x
assert sorted(valid)==[15,51,85,170,204,240,255]
for mask,x in valid.items():
    if mask==255:
        center=x/np.sqrt(-dot(x,x))
        neighbors=np.array([reflect(center,n) for n in N])
        lengths=np.arccosh(-neighbors@L@center)
        assert np.allclose(lengths,2*np.arcsinh(1/np.sqrt(2)))
        # Rank-four dual {4,4,3}, independently compare edge lengths.
        H=np.eye(4)
        for i,m in enumerate([4,4,3]):H[i,i+1]=H[i+1,i]=-np.cos(np.pi/m)
        M=gram_factor(H); v=np.linalg.solve(M@L,[-1.,0.,0.,0.]); v/=np.sqrt(-dot(v,v))
        assert np.allclose(np.arccosh(-dot(v,reflect(v,M[0]))),lengths[0])
    else:
        assert abs(dot(x,x))<1e-9 and x[3]>0
        p=x[:3]/x[3];assert np.allclose(sorted(abs(p)),[0,0,1])
        inactive=[i for i in range(8) if not (mask>>i)&1]
        g=G[np.ix_(inactive,inactive)]
        assert np.linalg.matrix_rank(g,tol=1e-9)==2
        assert np.allclose(np.sort(g,axis=1),np.tile([-1,0,0,1],(4,1)))
print('Ideal octahedral chamber: seven consistent masks, six square Euclidean cusp links; dual edge length',lengths[0])
