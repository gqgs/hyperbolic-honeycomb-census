"""Exact certified one-cap endpoint fixtures; finite patch and intrinsic straight-edge test."""
from pathlib import Path
import sys, json, math
from fractions import Fraction as F
from itertools import combinations
from collections import Counter
from scipy.spatial import ConvexHull
import numpy as np
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent/'coxeter-audit-checkpoint'
sys.path[:0]=[str(ROOT/'formal'),str(ROOT)]
from one_cap_frames import Geometry, CAPSETS, Problem, frames
from one_cap_residues import residues, primitive_vector, transform, product
from audit_geometry import faces
from face_cases import model_sites, placement, solids
O=(0,0,0,1)
def lor(a,b):
    return a[3]*b[3]-7*sum(a[i]*b[i] for i in range(3))
def md2(a,b):
    return F(lor(a,b)**2,lor(a,a)*lor(b,b))
def norm(v):
    a=np.array(v,float);a[:3]*=np.sqrt(7)
    a/=np.sqrt(lor(v,v))
    return a
def arc(a,b):
    a,b=norm(a),norm(b)
    ell=np.arccosh(8);t=np.linspace(0,1,13)
    return (a[None,:]*np.sinh((1-t[:,None])*ell)+b[None,:]*np.sinh(t[:,None]*ell))/np.sinh(ell)
def cell_faces(sites):
    points=sorted(sites);k=[tuple(F(x,v[3]) for x in v[:3]) for v in points]
    hull=ConvexHull(np.array(k,float))
    keys=set()
    for i,j,l in hull.simplices:
        a,b,c=k[i],k[j],k[l];u=tuple(y-x for x,y in zip(a,b));v=tuple(y-x for x,y in zip(a,c))
        n=(u[1]*v[2]-u[2]*v[1],u[2]*v[0]-u[0]*v[2],u[0]*v[1]-u[1]*v[0])
        d=sum(x*y for x,y in zip(a,n));val=[sum(x*y for x,y in zip(q,n))-d for q in k]
        assert min(val)>=0 or max(val)<=0
        keys.add(tuple(i for i,x in enumerate(val) if not x))
    assert Counter(map(len,keys))=={4:Counter({3:4}),12:Counter({3:4,6:4}),24:Counter({4:6,6:8})}[len(points)]
    result=[]
    for key in sorted(keys):
        seq=[min(key)]
        while len(seq)<len(key):
            seq.append(min(i for i in key if i not in seq and md2(points[seq[-1]],points[i])==64))
        assert md2(points[seq[-1]],points[seq[0]])==64
        result.append(tuple(points[i] for i in seq))
    return result

def main():
    geo=Geometry(CAPSETS[0]); prob=Problem(geo,geo.group)
    cs,ns,ss=frames()
    rows=residues(cs,ns,ss,0,0)[0].rows
    assert rows==residues(cs,ns,ss,1,0)[0].rows
    rays=[primitive_vector((*p,24)) for p in geo.pts]
    canonical=[geo.flags[f][0] for f in prob.reps]
    selected=[next(i for i,u in enumerate(rows) if transform(u.frame,rays[canonical[u.state]])==v) for v in rays]
    triangles=faces(geo.pts); model=solids()
    sites=[]
    for ids in triangles:
        kind,matrix,_,_=placement([geo.pts[j] for j in ids],model)
        d,seeds=model_sites(kind)
        sites.append(tuple(primitive_vector(tuple(sum(a*b for a,b in zip(row,(*z,d))) for row in matrix)) for z in seeds))
    assert Counter(map(len,sites))=={4:8,12:24,24:24}
    model_edges=[[(a,b) for a,b in combinations(pts,2) if md2(a,b)==64] for pts in sites]
    assert Counter(map(len,model_edges))=={6:8,18:24,36:24}
    model_faces=[cell_faces(pts) for pts in sites]
    out={}
    same_link=np.array(geo.pts,float)/9
    out['link']=same_link;out['link_faces']=np.array(triangles)
    meta={'fixture':'e76390e02c052268f47ebc9edf58b2c5fce9a518','histogram':[21,3,0,3,3],'certified_faces':len(triangles),'cases':[]}
    for e in range(2):
        mixed=[]; mats=[]; paths=[]; edges=set(); owners=set(); face_map={}
        for d,idx in enumerate(selected):
            u=rows[idx];step=ss[e][u.state][0];dest=canonical[ns[e][u.state][0]]
            m,_=product(u.frame,step);mats.append(m)
            assert transform(m,O)==rays[d] and transform(m,rays[dest])==O
            ro=tuple(-x for x in geo.pts[d]);de=tuple(-x for x in geo.pts[dest])
            at_root=ro in geo.pts; at_far=de in geo.pts
            if at_root!=at_far:
                mixed.append(d)
                if at_root:
                    continuation=rays[geo.pts.index(ro)]
                    path=(continuation,O,rays[d])
                else:
                    continuation=transform(m,rays[geo.pts.index(de)])
                    path=(O,rays[d],continuation)
                assert md2(path[0],path[1])==md2(path[1],path[2])==64
                assert md2(path[0],path[2])==16129
                paths.append(path)
        assert mixed==([], [1,8,9,12,24,27])[e]
        for m in [None]+mats:
            for pts,eds,fcs in zip(sites,model_edges,model_faces):
                tr=lambda x: transform(m,x) if m is not None else x
                owner=frozenset(tr(x) for x in pts)
                if owner in owners:continue
                owners.add(owner)
                for f in fcs:
                    pf=tuple(tr(v) for v in f)
                    if max(float(md2(O,v)) for v in pf)<125**2:
                        face_map.setdefault(frozenset(pf),pf)
                for p,q in eds:
                    a,b=tr(p),tr(q)
                    edges.add(tuple(sorted((a,b))))
        # Only exact edges with both endpoints within a bounded observer ball;
        # no inferred links, and no assertion that the entire H³ is displayed.
        selected_edges=sorted((a,b) for a,b in edges if max(float(md2(O,a)),float(md2(O,b)))<125**2)
        assert all(md2(a,b)==64 for a,b in selected_edges)
        print('endpoint',e,'cells',len(owners),'edges',len(edges),'visible edges',len(selected_edges),'asymmetric',mixed,flush=True)
        for count in (3,4,6):
            polys=[f for f in face_map.values() if len(f)==count]
            out['faces'+str(e)+'_'+str(count)]=np.array([np.concatenate([arc(a,b)[::3][:-1] for a,b in zip(f,f[1:]+f[:1])],axis=0) for f in polys]).reshape(-1,count*4,4)
        print('selected faces',Counter(map(len,face_map)),flush=True)
        out['edges'+str(e)]=np.stack([arc(a,b) for a,b in selected_edges])
        out['highlight'+str(e)]=np.array([np.concatenate((arc(a,b)[:-1],arc(b,c)),axis=0) for a,b,c in paths]).reshape(-1,25,4)
        out['tested'+str(e)]=np.array([arc(O,rays[d]) for d in mixed]).reshape(-1,13,4)
        out['continuation'+str(e)]=np.array([arc(a,b) if b==O else arc(b,c) for a,b,c in paths]).reshape(-1,13,4)
        out['root'+str(e)]=np.stack([arc(O,r) for r in rays])
        meta['cases'].append({'endpoint':e,'coarse_cells':len(owners),'all_edges':len(edges),'visible_edges':len(selected_edges),'visible_faces':len(face_map),'asymmetric_directions':mixed,'continuation_paths':paths})
    np.savez_compressed(HERE/'geometry.npz',**out)
    (HERE/'verification.json').write_text(json.dumps(meta,indent=2))
if __name__=='__main__':main()
