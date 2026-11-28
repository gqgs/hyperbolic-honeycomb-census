"""Continuous projections of a future, unit, standard-signature hyperboloid point."""
import numpy as np

def model_projection(x, a):
    """a=1: Poincaré ball; a=0: Klein ball; in-between: radial diffeomorphism."""
    x=np.asarray(x,dtype=float)
    if not 0 <= a <= 1:
        raise ValueError("a must be between 0 and 1")
    return x[..., :3]/(x[..., 3:]+a)

def from_poincare(p, a):
    p=np.asarray(p,dtype=float)
    if not 0 <= a <= 1:
        raise ValueError("a must be between 0 and 1")
    return 2*p / ((1+a)+(1-a)*np.sum(p*p,axis=-1,keepdims=True))

def observer_boost(x, direction, distance):
    """Move the observer by signed hyperbolic distance along a unit direction."""
    x=np.asarray(x,dtype=float)
    n=np.asarray(direction,dtype=float); n=n/np.linalg.norm(n)
    v,w=x[...,:3],x[...,3:]
    parallel=np.sum(v*n,axis=-1,keepdims=True)
    c,s=np.cosh(distance),np.sinh(distance)
    return np.concatenate((v+((c-1)*parallel-s*w)*n,c*w-s*parallel),axis=-1)

def interior_perspective(x, focal=1):
    """Project directions in the local orthonormal frame, camera looking along +z.
    Caller clips sampled edge segments to z>0 before perspective division.
    """
    x=np.asarray(x,dtype=float); z=x[...,2:3]
    return focal*x[...,:2]/z

if __name__=="__main__":
    rng=np.random.default_rng(172)
    v=rng.normal(size=(500,3))*3
    x=np.c_[v,np.sqrt(1+np.sum(v*v,axis=1))]
    p=model_projection(x,1)
    for a in np.linspace(0,1,101):
        np.testing.assert_allclose(model_projection(x,a),from_poincare(p,a),rtol=1e-12,atol=1e-12)
        assert np.all(np.linalg.norm(model_projection(x,a),axis=-1)<1)
    for d in (-2,-.7,0,.7,2):
        y=observer_boost(x,[1,2,3],d)
        np.testing.assert_allclose(y[:,3]**2-np.sum(y[:,:3]**2,axis=-1),np.ones(len(v)),atol=1e-10)
        np.testing.assert_allclose(observer_boost(y,[1,2,3],-d),x,rtol=1e-12,atol=1e-12)
    # Klein geodesic: normalized Lorentz linear span maps to a straight chord.
    A,B=x[:2]; t=np.linspace(0,1,100)[:,None]; y=(1-t)*A+t*B
    y/=np.sqrt(y[:,3:]**2-np.sum(y[:,:3]**2,axis=-1,keepdims=True))
    k=model_projection(y,0)
    assert np.max(np.linalg.norm(np.cross(k-k[0],k[-1]-k[0]),axis=-1))<1e-12
    print("projection identities, boosts, and Klein chord verified")

