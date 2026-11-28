"""Private fixed-metric census visualizations; exact link geometry and schematic counts.
Run: python render.py links|census [--still FRAME] [--size 1080] [--fps 60]
"""
import argparse, itertools, math, json, subprocess, pathlib
from functools import lru_cache
from collections import Counter
import numpy as np
from scipy.spatial import ConvexHull, cKDTree
from PIL import Image, ImageDraw, ImageFont
BASE=pathlib.Path(__file__).parent
NAMES=["Unrotated","One cap","Two sharing an axis","Two opposite caps","Three caps","Four alternating"]
COUNTS=[1,3053,3744,0,3443,1]
CHIRAL=[0,104,144,0,122,0]
HISTS=[(24,0,0,0,6),(21,3,0,3,3),(18,6,1,4,1),(18,6,0,6,0),(15,9,3,3,0),(12,12,6,0,0)]
PALETTE=np.array([[222,167,83],[75,190,184],[134,117,210]])
BG=(9,13,24); IVORY=(242,237,224); MUTED=(161,177,192)
FONT='/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf'
BOLD='/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf'
SERIF='/usr/share/fonts/truetype/dejavu/DejaVuSerif.ttf'
@lru_cache(maxsize=None)
def font(sz,b=False,serif=False):return ImageFont.truetype(SERIF if serif else BOLD if b else FONT,sz)
def text(d,xy,s,sz=25,fill=IVORY,b=False,align='mm',serif=False):
    d.text(xy,s,font=font(sz,b,serif),fill=tuple(fill),anchor=align)
@lru_cache(maxsize=None)
def background(N):
    y,x=np.mgrid[-1:1:complex(N),-1:1:complex(N)]
    w=np.exp(-2.4*(x*x+y*y))
    arr=np.stack([9+8*w,13+13*w,24+18*w],axis=-1)
    return Image.fromarray(np.uint8(arr))
def rotation(a,b):
    ca,sa,cb,sb=math.cos(a),math.sin(a),math.cos(b),math.sin(b)
    return np.array([[ca,0,sa],[0,1,0],[-sa,0,ca]])@np.array([[1,0,0],[0,cb,-sb],[0,sb,cb]])
def unit(v):return v/np.linalg.norm(v,axis=-1,keepdims=True)
def make_links():
    v=np.array([p for p in itertools.product(range(-3,4),repeat=3) if sum(x*x for x in p)==9],int)*3
    f=ConvexHull(v).simplices
    assert len(v)==30 and len(f)==56
    axes=[(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)]
    selections=[[],[axes[0]],[axes[0],axes[1]],[axes[0],(-1,-1,-1)],axes[:3],axes]
    result=[]
    for sel in selections:
        local=v[f].copy()
        used=set()
        for axis in sel:
            a=np.array(axis)
            indices=np.flatnonzero(np.all(v[f]@a>=9,axis=1))
            assert len(indices)==10 and not used.intersection(indices)
            used.update(indices)
            vs=local[indices]; dots=vs@a
            assert np.all((2*dots)%3==0)
            local[indices]=(2*dots[...,None]//3)*a-vs
        unique=np.unique(local.reshape(-1,3),axis=0)
        assert len(unique)==30 and (np.sum(unique*unique,axis=1)==81).all()
        edge_uses=Counter()
        triangles=[]
        for tri in local:
            a,b,c=tri;n=np.cross(b-a,c-a); h=n@a
            if h<0:n=-n;h=-h
            assert h>0 and sum((unique@n)==h)==3 and np.all(unique@n<=h)
            dots=sorted([a@b,b@c,c@a])
            kind={(72,72,72):0,(54,54,72):1,(54,54,63):2}[tuple(dots)]
            triangles.append((tri/9.0,kind))
            for u,w in itertools.combinations(map(tuple,tri),2):edge_uses[tuple(sorted((u,w)))]+=1
        assert Counter(k for _,k in triangles)=={0:8,1:24,2:24} and len(edge_uses)==84 and set(edge_uses.values())=={2}
        result.append(triangles)
    return result
def paths(links):
    result=[]
    for ll in links:
        tmp=[]
        for tri,k in ll:
            p=np.concatenate([unit((1-t[:,None])*a+t[:,None]*b) for a,b in zip(tri,np.roll(tri,-1,axis=0)) for t in [np.arange(12)/12]])
            tmp.append((p,unit(tri.mean(axis=0)),k))
        result.append(tmp)
    return result
def clip_front(poly):
    out=[]
    for a,b in zip(poly,np.roll(poly,-1,axis=0)):
        if a[2]>=0:out.append(a)
        if (a[2]>=0)!=(b[2]>=0):
            t=a[2]/(a[2]-b[2]);q=unit(a+t*(b-a));out.append(q)
    return np.array(out)
def sphere(d,center,R,path,rot,zero=False):
    x,y=center
    d.ellipse((x-R,y-R,x+R,y+R),fill=(15,22,35),outline=(77,97,113),width=2)
    for p,c,k in sorted(path,key=lambda item:(item[1]@rot.T)[2]):
        pp=clip_front(p@rot.T)
        if len(pp)<3:continue
        cc=c@rot.T
        intensity=.45+.55*max(0,float(cc@np.array([-.35,-.35,.87])))
        col=np.uint8(PALETTE[k]*intensity+np.array([9,12,18]))
        if zero:col=np.uint8(.45*col+.55*np.array([39,43,59]))
        coords=[(x+R*a,y-R*b) for a,b in pp[:,:2]]
        d.polygon(coords,fill=tuple(col),outline=(28,43,59),width=1)
    d.ellipse((x-R,y-R,x+R,y+R),outline=(112,137,151) if not zero else (89,87,109),width=2)
def links_frame(N,phase,paths_):
    im=background(N).copy();d=ImageDraw.Draw(im);s=N/1080
    # render at reference 1080 then resize only for exploratory still; final preview N=1080.
    assert N==1080
    text(d,(540,63),"Six local geometries",48,serif=True)
    text(d,(540,110),"Exactly 56 spherical cell corners at each vertex",23,MUTED)
    for i in range(6):
        x=190+350*(i%3);y=283+390*(i//3)
        angle=2*math.pi*phase+0.16
        sphere(d,(x,y),128,paths_[i],rotation(angle,.43+0.13*math.sin(angle)),i==3)
        text(d,(x,y+156),NAMES[i],22,IVORY,b=True)
        text(d,(x,y+192),f"{COUNTS[i]:,} global class"+("es" if COUNTS[i]!=1 else ""),25,(233,181,102) if i==3 else (108,214,193),b=True)
        if i==3:text(d,(x,y+220),"locally valid; globally excluded",15,MUTED)
    # legend
    for x,k,s in [(110,0,"Tetrahedron 8"),(376,1,"Truncated tetrahedron 24"),(753,2,"Truncated octahedron 24")]:
        d.ellipse((x-9,960,x+9,978),fill=tuple(PALETTE[k]));text(d,(x+22,969),s,17,MUTED,align='lm')
    text(d,(540,1026),"Fixed edge length arcosh(8)  ·  10,242 classes in total",21,IVORY)
    return im
def make_points():
    # Hexagonal lattice inside a disk, exactly 10,612 slots. Sort by angle
    # and distribute the certified counts into contiguous sectors.
    step=5.8; R=math.sqrt(10612*step*step*math.sqrt(3)/2/math.pi)
    pts=np.array([(step*(i+.5*(j%2)),step*math.sqrt(3)/2*j) for j in range(-70,71) for i in range(-70,71)])
    order=np.argsort(np.sum(pts**2,axis=1),kind='stable')[:10612]
    pts=pts[order]; order=np.argsort((np.arctan2(pts[:,1],pts[:,0])+math.pi/2)%(2*math.pi),kind='stable');pts=pts[order]
    full=[];split=[];col=[];gold=[];ids=[]
    colors=np.array([[242,237,224],[106,203,192],[111,162,222],[87,88,100],[159,130,224],[242,237,224]],float)
    pos=0
    for k,(count,nch) in enumerate(zip(COUNTS,CHIRAL)):
        n=count+nch
        if not n:continue
        q=pts[pos:pos+n];pos+=n
        tree=cKDTree(q);_,nn=tree.query(q,k=min(10,n))
        rng=np.random.default_rng(27+k);available=np.ones(n,bool)
        pairs=[]
        for i in rng.permutation(n):
            if len(pairs)>=nch:break
            if not available[i]:continue
            for j in np.atleast_1d(nn[i])[1:]:
                if available[j]:
                    available[i]=available[j]=False;pairs.append((i,j));break
        assert len(pairs)==nch
        for i in np.flatnonzero(available):
            full.append(q[i]);split.append(q[i]);col.append(colors[k]);gold.append(False);ids.append(k)
        for i,j in pairs:
            mid=(q[i]+q[j])/2
            full.extend([mid,mid]);split.extend([q[i],q[j]])
            col.extend([(247,189,93),(255,226,156)]);gold.extend([True,True]);ids.extend([k,k])
    assert pos==10612 and len(full)==10612 and sum(gold)==740 and len(np.unique(full,axis=0))==10242
    return np.array(full),np.array(split),np.array(col),np.array(gold),np.array(ids)
def census_frame(N,phase,point_data):
    assert N==1080
    full,split,col,gold,ids=point_data
    # continuous periodic unfold, held at endpoints for readability.
    u=.5-.5*math.cos(2*math.pi*phase)
    w=np.clip((u-.12)/.76,0,1);w=w*w*(3-2*w)
    rot=.12*math.sin(2*math.pi*phase)
    c,s=math.cos(rot),math.sin(rot);mat=np.array([[c,-s],[s,c]])
    pp=((1-w)*full+w*split)@mat.T;pp+=np.array([540,517])
    im=background(N).copy();d=ImageDraw.Draw(im)
    text(d,(540,56),"The honeycomb census",48,serif=True)
    if w<.001: label="10,242"; sub="classes under all ambient isometries"
    elif w>.999: label="10,612";sub="classes under orientation-preserving isometries"
    else:label="370 chiral classes";sub="each splits into a pair of mirror orientations"
    text(d,(540,121),label,48,b=True,fill=(243,216,159))
    text(d,(540,166),sub,22,MUTED)
    # exact point schematic; no implied geometry.
    d.ellipse((221,198,859,836),outline=(34,49,65),width=1)
    arr=np.array(im)
    # fast soft splats computed as max onto background, not additive
    for dy in range(-2,3):
        for dx in range(-2,3):
            dist2=(dx*dx+dy*dy)
            if dist2>5:continue
            weight=[1.0,.85,.58,.0,.32,.14][dist2]
            if weight<=0:continue
            p=np.round(pp).astype(int);x=p[:,0]+dx;y=p[:,1]+dy
            v=(col*weight+np.array(BG)*(1-weight)).astype(np.uint8)
            for j in range(3):np.maximum.at(arr[:,:,j],(y,x),v[:,j])
    im=Image.fromarray(arr);d=ImageDraw.Draw(im)
    # static grouping legend and exact counts
    entries=[("One cap",3053,104,(106,203,192)),("Two sharing an axis",3744,144,(111,162,222)),("Three caps",3443,122,(159,130,224))]
    for x,(name,n,c,color) in zip([190,540,890],entries):
        text(d,(x,873),name,21,color,b=True)
        text(d,(x,909),f"{n:,}  ·  {c} chiral",22,IVORY)
    text(d,(540,951),"Waterman + four alternating: 1 each  ·  Opposite caps: 0",19,MUTED)
    text(d,(540,995),"One point = one class  ·  gold = handedness split",20,(235,187,115))
    text(d,(540,1032),"Schematic census, not a spatial embedding of honeycombs",16,MUTED)
    return im
def main():
    ap=argparse.ArgumentParser();ap.add_argument('kind',choices=['links','census']);ap.add_argument('--still',type=int);ap.add_argument('--size',type=int,default=1080);ap.add_argument('--fps',type=int,default=60);ap.add_argument('--duration',type=int,default=12);a=ap.parse_args()
    data=paths(make_links()) if a.kind=='links' else make_points()
    fn=links_frame if a.kind=='links' else census_frame
    frames=a.fps*a.duration
    def frame(i):return fn(1080,(i%frames)/frames,data)
    if a.still is not None:frame(a.still).save(BASE/f'{a.kind}-{a.still}.png');return
    # Exact source periodicity verified before encoding.
    assert frame(0).tobytes()==frame(frames).tobytes()
    out=BASE/f'{a.kind}-1080p60.mp4'
    cmd=['ffmpeg','-v','error','-y','-f','rawvideo','-pixel_format','rgb24','-video_size','1080x1080','-framerate',str(a.fps),'-i','-','-c:v','libx264','-preset','fast','-crf','16','-pix_fmt','yuv420p','-colorspace','bt709','-color_primaries','bt709','-color_trc','bt709','-movflags','+faststart',str(out)]
    p=subprocess.Popen(cmd,stdin=subprocess.PIPE)
    for i in range(frames):
        p.stdin.write(frame(i).tobytes())
        if i%120==0:print(a.kind,i,flush=True)
    p.stdin.close();assert p.wait()==0
if __name__=='__main__':main()
