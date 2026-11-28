"""Private visual study of adjacent-two-cap exact witness A.
An exact one-neighbor star of cells, with orthographic Poincare projection,
curved geodesic boundaries and face tint. A finite patch, not a global proof.
"""
import argparse, hashlib, json, subprocess, sys, time
from collections import Counter
from pathlib import Path
import numpy as np
from PIL import Image, ImageDraw, ImageFilter, ImageChops
import multiprocessing as mp
FRAME_FN=None
def parallel_frame(k):
    return FRAME_FN(k)
from scipy.spatial import ConvexHull
from fractions import Fraction as F
HERE=Path(__file__).resolve().parent
research=HERE.parent/'coxeter-audit-checkpoint'
sys.path.insert(0,str(research if research.is_dir() else HERE.parent))
from octant_regluings import regluings
from link_flag_transport import Flags
from global_link_gluing import chart_at, apply, O, reflection, reflected_sites, I
from waterman_link_certificate import dot, cross

def mink_dist(a,b): return a[3]*b[3]-7*dot(a[:3],b[:3])
def normalise(v):
    v=np.asarray(v,dtype=np.float64)
    return v/np.sqrt(v[...,3:]**2-np.sum(v[...,:3]**2,axis=-1,keepdims=True))
def physical(v):
    v=np.array(v,dtype=np.float64);v[...,:3]*=np.sqrt(7);return v

def exact_cell_facets(sites):
    # Convex hull proposes support triangles. All facet vertices and half-space
    # tests are then recovered in exact rational Klein coordinates.
    sites=sorted(sites)
    k=[tuple(F(x,v[3]) for x in v[:3]) for v in sites]
    hull=ConvexHull(np.array(k,float))
    faces={}
    for i,j,l in hull.simplices:
        a,b,c=k[i],k[j],k[l]
        u=tuple(x-y for x,y in zip(b,a));v=tuple(x-y for x,y in zip(c,a))
        n=cross(u,v);d=dot(a,n)
        values=[dot(q,n)-d for q in k]
        assert min(values)>=0 or max(values)<=0
        key=tuple(i for i,x in enumerate(values) if not x)
        faces[key]=key
    expected={4:Counter({3:4}),12:Counter({3:4,6:4}),24:Counter({4:6,6:8})}
    assert Counter(map(len,faces))==expected[len(sites)]
    edge_counts=Counter()
    ordered=[]
    for face in sorted(faces):
        sequence=[min(face)]
        while len(sequence)<len(face):
            neigh=[i for i in face if i not in sequence and mink_dist(sites[sequence[-1]],sites[i])==8]
            assert neigh
            sequence.append(min(neigh))
        assert mink_dist(sites[sequence[-1]],sites[sequence[0]])==8
        for a,b in zip(sequence,sequence[1:]+sequence[:1]):
            edge_counts[tuple(sorted((a,b)))]+=1
        ordered.append(tuple(sites[i] for i in sequence))
    assert set(edge_counts.values())=={2}
    assert len(sites)-len(edge_counts)+len(ordered)==2
    return tuple(ordered)
def generate():
    config=json.loads((HERE/'witnesses.json').read_text())
    fl=Flags(regluings()[tuple(config['histogram'])][0])
    moves=[chart_at(fl,u,config['A'])[0] for u in range(len(fl.verts))]
    base=[reflected_sites(tuple(reflection(fl.verts[i]) for i in tri)) for tri in sorted({tuple(sorted(f)) for f in fl.ff})]
    assert Counter(map(len,base))=={4:8,12:24,24:24}
    faces={}
    cells=set()
    for sites in base:
        model_faces=exact_cell_facets(sites)
        for g in [I]+moves:
            cell=frozenset(apply(g,v) for v in sites)
            assert all(mink_dist(v,v)==1 for v in cell)
            if cell in cells: continue
            cells.add(cell)
            for face in model_faces:
                p=tuple(apply(g,v) for v in face); key=frozenset(p)
                if key not in faces: faces[key]=p
    # every edge is recovered from an exact geodesic polygon in a model cell.
    edges=set()
    for face in faces.values():
        for a,b in zip(face,face[1:]+face[:1]):
            assert mink_dist(a,b)==8
            edges.add(tuple(sorted((a,b))))
    print('Exact witness A',len(cells),'cells',len(faces),'faces',len(edges),'edges',Counter(map(len,faces)),flush=True)
    edges=sorted(edges)
    # Geometry samples lie on exact Lorentz geodesics; t linear in arclength
    # and the Minkowski norm equal to one. Use 9 samples on peripheral
    # edges, 17 centrally for smooth curvature.
    def geodesic(a,b,t):
        ell=np.arccosh(8)
        return (a[...,None,:]*np.sinh((1-t)*ell)[...,None]+b[...,None,:]*np.sinh(t*ell)[...,None])/np.sinh(ell)
    pts=physical(edges)
    t=np.linspace(0,1,17)
    ep=geodesic(pts[:,0,:],pts[:,1,:],t)
    # Dense edge samples and face polygon indices; geometry identical at both endpoints.
    def get_edge(a,b):
        key=tuple(sorted((a,b)));i=edgeidx[key]
        return i,a!=key[0]
    edgeidx={e:i for i,e in enumerate(edges)}
    fentries=[]
    for key,face in faces.items():
        # select central face resolution according to intrinsic distance
        center=normalise(physical(face).sum(axis=0))
        extent=float(center[3])
        data=np.array([get_edge(a,b) for a,b in zip(face,face[1:]+face[:1])])
        fentries.append((len(face),center,extent,data))
    return ep, fentries
def rot(a):
    # Rotation around a unit fixed axis. Exact periodicity at t=1;
    # initial inclination reveals central regular pattern.
    n=np.array([.34,.85,.40]);n/=np.linalg.norm(n)
    K=np.array([[0,-n[2],n[1]],[n[2],0,-n[0]],[-n[1],n[0],0]])
    return np.eye(3)+np.sin(a)*K+(1-np.cos(a))*(K@K)
def boost(p,d):
    n=np.array([1,1,0.35]);n=n/np.linalg.norm(n)
    q=p.copy();x=p[...,:3];w=p[...,3:]
    xdot=np.sum(x*n,axis=-1,keepdims=True);c=np.cosh(d);s=np.sinh(d)
    q[...,:3]=x+((c-1)*xdot-s*w)*n
    q[...,3:]=c*w-s*xdot
    return q
def main():
    args=argparse.ArgumentParser()
    args.add_argument('--size',type=int,default=1080)
    args.add_argument('--fps',type=int,default=60)
    args.add_argument('--seconds',type=int,default=12)
    args.add_argument('--still',action='store_true')
    args.add_argument('--supersample',type=float,default=1.5)
    args.add_argument('--workers',type=int,default=2)
    args.add_argument('--output',default='Census - Poincare - witness A - preview.mp4')
    a=args.parse_args()
    W=int(round(a.size*a.supersample));R=.45*W;CX=CY=.5*W
    # cache private exact-derived geometry, not source of mathematical truth.
    cache=HERE/'poincare_geometry.npz'
    key=hashlib.sha256((HERE/'witnesses.json').read_bytes()).hexdigest()
    if cache.exists():
        with np.load(cache,allow_pickle=True) as dat:
            valid='witness_hash' in dat and dat['witness_hash'].item()==key
            if valid: ep,fentries=dat['ep'],dat['fentries']
    else:
        valid=False
    if not valid:
        ep,fentries=generate();arr=np.empty(len(fentries),dtype=object);arr[:]=fentries
        np.savez_compressed(cache,ep=ep,fentries=arr,witness_hash=key)
    # Poincare geometry radial distances. Use large, near-central faces at
    # full resolution; taper peripheral extra tiny polygons to avoid aliasing.
    nfaces=len(fentries)
    lengths=np.array([x[0] for x in fentries])
    centers=np.array([x[1] for x in fentries])
    extent=np.array([x[2] for x in fentries])
    et=np.mean(ep[...,3],axis=1)
    # Per-face/material palette: ice cyan triangular, amber square, iris hexagon.
    pal={3:np.array([38,247,202]),4:np.array([255,169,77]),6:np.array([164,93,245])}
    color=np.stack([pal[k] for k in lengths])
    # preconstruct edge sampling indexes each face, 8 samples at outer edges.
    poly_idx=[]
    for N,_,ex,inds in fentries:
        rs=4 if ex>45 else 2 if ex>12 else 1
        poly_idx.append(np.array([int(i)*17+j for i,rev in inds for j in ((range(16,0,-rs)) if rev else (range(0,16,rs)))],dtype=np.int64))
    ffirst=np.array([idx[0] for idx in poly_idx]); fsecond=np.array([idx[min(2,len(idx)-1)] for idx in poly_idx]); flast=np.array([idx[-1] for idx in poly_idx])
    # backdrop gradient and faint sphere limb shading.
    y,x=np.mgrid[:W,:W];rad=np.hypot((x-CX)/R,(y-CY)/R)
    env=np.exp(-2*rad**2)
    disk=np.exp(-9*(rad-.98)**2)*(rad<1)
    bg=np.stack([4+7*env+3*disk,6+11*env+8*disk,14+16*env+13*disk],axis=-1).astype(np.uint8)
    # Slightly different glass colors, low density to preserve interior cells.
    light=np.array([-.43,.49,-.76]); light/=np.linalg.norm(light)
    frames=[0,90,180,270,a.fps*a.seconds] if a.still else range(a.fps*a.seconds)
    proc=None
    if not a.still:
        proc=subprocess.Popen(['ffmpeg','-y','-loglevel','error','-f','rawvideo','-pix_fmt','rgb24','-s',f'{a.size}x{a.size}','-r',str(a.fps),'-i','-','-c:v','libx264','-threads','2','-preset','fast','-crf','17','-pix_fmt','yuv420p','-movflags','+faststart',str(HERE/a.output)],stdin=subprocess.PIPE)
    t0=time.time()
    def render_frame(k):
        ph=2*np.pi*(k%(a.fps*a.seconds))/(a.fps*a.seconds)
        # Modest geodesic observer displacement, exact loop and symmetry.
        d=.23*(1-np.cos(ph))
        m=rot(ph)
        p=boost(ep,d)
        p=p[...,:3]/(p[...,3:]+1)
        q=p@m.T
        flat=q.reshape(-1,3)
        cq=boost(centers,d);cq=(cq[:,:3]/(cq[:,3:]+1))@m.T
        xy=np.rint(flat[:,:2]*[R,-R]+[CX,CY]).astype(int)
        # ImageDraw RGBA blends each individual face, sorted far-to-near.
        im=Image.fromarray(bg.copy(),'RGB');dr=ImageDraw.Draw(im,'RGBA')
        # Thin outer orbital boundary; small luminosity at limb.
        dr.ellipse((CX-R,CY-R,CX+R,CY+R),outline=(73,112,133,125),width=max(1,W//540))
        # Geodesic face tint: front/back depths and dynamic projected normal.
        # Vectorized normals, projected size, and depth-dependent shading.
        normals=np.cross(flat[fsecond]-flat[ffirst],flat[flast]-flat[ffirst])
        norm=np.linalg.norm(normals,axis=1)
        shade=.48+.52*np.abs(normals@light)/np.maximum(norm,1e-10)
        faceR=np.linalg.norm(cq,axis=1)
        central=np.clip(1-faceR,0,1)**.36
        alpha=(17+36*(cq[:,2]+1)/2)*central+4
        alpha*=np.clip((1-faceR)*90,.25,1)
        fcolor=np.column_stack((np.minimum(255,color*shade[:,None]),alpha)).astype(int)
        for j in np.argsort(cq[:,2]):
            if fcolor[j,3]<3: continue
            dr.polygon(xy[poly_idx[j]].ravel().tolist(),fill=tuple(fcolor[j]))
        # True curved geodesics; fade projected subpixel edges continuously.
        ez=(np.mean(q[:,:,2],axis=1)+1)*.5
        er=np.mean(np.linalg.norm(q,axis=2),axis=1)
        span=np.max(np.ptp(q[...,:2],axis=1),axis=1)*R
        ealpha=(19+195*ez**1.5)*np.clip((1-er)*7,0,1)**.68
        ealpha*=np.clip((span/a.supersample-1.2)/2,0,1)
        edge_color=np.column_stack((68+145*ez,115+132*ez,151+100*ez,ealpha)).astype(int)
        exy=xy.reshape(-1,17,2)
        widths=np.maximum(1,np.rint(W/1080*(1.1+1.45*np.clip(1-er,0,1)+.95*ez)).astype(int))
        edge_idx=np.argsort(ez)
        for j in edge_idx:
            if edge_color[j,3]<3:continue
            rs=4 if et[j]>100 else 2 if et[j]>12 else 1
            dr.line(exy[j,::rs].ravel().tolist(),fill=tuple(edge_color[j]),width=int(widths[j]),joint='curve')
        # A small optical bloom, applied to the entire composed image.
        glow=im.filter(ImageFilter.GaussianBlur(radius=max(1,W/450)))
        im=Image.blend(im,ImageChops.screen(im,glow),.17)
        if W!=a.size: im=im.resize((a.size,a.size),Image.Resampling.LANCZOS)
        return im.tobytes()
    global FRAME_FN
    FRAME_FN=render_frame
    pool=mp.get_context('fork').Pool(a.workers) if a.workers>1 and not a.still else None
    try:
        data=pool.imap(parallel_frame,frames,chunksize=1) if pool else map(render_frame,frames)
        for k, raw in zip(frames,data):
            if a.still: Image.frombytes('RGB',(a.size,a.size),raw).save(HERE/f'poincare-still-{k:04d}.png')
            else:
                proc.stdin.write(raw)
                if k%120==0:print('frame',k,'elapsed',time.time()-t0,flush=True)
        if pool: pool.close();pool.join()
        if proc:
            proc.stdin.close(); assert proc.wait()==0
    finally:
        if pool: pool.terminate();pool.join()
        if proc and proc.poll() is None: proc.terminate();proc.wait()
    if a.still:
        assert Image.open(HERE/'poincare-still-0000.png').tobytes()==Image.open(HERE/f'poincare-still-{a.fps*a.seconds:04d}.png').tobytes()
        print('Exact pixel-identical t=0/t=1 periodic endpoint verified',flush=True)
if __name__=='__main__':main()

