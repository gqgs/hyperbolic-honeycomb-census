"""Private visualization of adjacent-two-cap census witness A.
Geodesic polygon faces derive from exact supporting facets, never proximity.
Render in an observer-centered tangent perspective; points and edges are
projected directly from the hyperboloid. No publication or novelty claim.
"""
from pathlib import Path
from collections import Counter
from fractions import Fraction as F
import os, sys, math, json, ctypes as C, subprocess, argparse, time
os.environ.setdefault('LP_NUM_THREADS','3')
import numpy as np
from PIL import Image
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent/'coxeter-audit-checkpoint' if (ROOT.parent/'coxeter-audit-checkpoint').is_dir() else ROOT.parent))
from octant_regluings import regluings
from link_flag_transport import Flags
from global_link_gluing import chart_at, apply, O, I, reflection, reflected_sites, multiply, site
from cyclic_hull_audit import hull_graph, verify_cell
from waterman_link_certificate import dot

def metric(a,b): return a[3]*b[3]-7*dot(a[:3],b[:3])
def normalized(x):
    x=np.asarray(x,float); m=np.maximum(1e-10,x[...,3]**2-(x[...,:3]**2).sum(-1))
    return x/np.sqrt(m)[...,None]
def standard(x):
    x=np.asarray(x,float); x[...,:3]*=math.sqrt(7); return x

def geometry(cache, maxroot=22):
    if cache.exists():
        d=np.load(cache); return d['triangles'], d['lines'], json.loads(str(d['stats']))
    z=json.loads((ROOT/'witnesses.json').read_text())
    f=Flags(regluings()[tuple(z['histogram'])][0]); moves=[chart_at(f,u,z['A'])[0] for u in range(len(f.verts))]
    charts={O:I}
    for m in moves:
        charts.setdefault(site(m),m)
        for n in moves:
            q=multiply(m,n); charts.setdefault(site(q),q)
    # Closed initial stars (every face and edge); second shell out to w cutoff.
    selected={x:m for x,m in charts.items() if x[3]<=maxroot}
    print('star charts',len(selected),'of',len(charts),flush=True)
    local_cells=[]; local_faces={}; local_edges=set()
    for tri in sorted({tuple(sorted(fa)) for fa in f.ff}):
        cell=reflected_sites(tuple(reflection(f.verts[i]) for i in tri))
        graph=hull_graph(cell); facets, edges=graph
        verify_cell(cell,graph,metric,F(8))
        local_cells.append(tuple(sorted(cell)))
        for facet in facets:
            key=tuple(sorted(facet))
            if key in local_faces: continue
            boundary=[e for e in edges if set(e)<=facet]
            curr=key[0]; prev=None; ring=[]
            while curr not in ring:
                ring.append(curr)
                adj=sorted(q for e in boundary for q in e if curr in e and q!=curr)
                assert len(adj)==2
                following=adj[0] if adj[0]!=prev else adj[1]
                prev,curr=curr,following
            assert curr==ring[0] and set(ring)==set(facet)
            local_faces[key]=ring
        local_edges.update(edges)
    local_vertices=sorted({v for face in local_faces.values() for v in face})
    faces={}; edges=set()
    cells=set()
    for i,m in enumerate(selected.values()):
        trans={x:apply(m,x) for x in local_vertices}
        assert all(metric(v,v)==1 for v in trans.values())
        for face in local_faces.values():
            ring=[trans[v] for v in face]; key=tuple(sorted(ring))
            faces.setdefault(key,ring)
        for a,b in local_edges:
            e=tuple(sorted((trans[a],trans[b]))); edges.add(e)
        for c in local_cells: cells.add(tuple(sorted(trans[v] for v in c)))
    assert all(metric(a,b)==8 for a,b in edges)
    # Coherent distance and lighting attributes for genuine boundary polygons.
    # Fragment color is independent of cell overlap; shared faces counted once.
    # Need not render the very remote faces whose centers are far outside view.
    pal={3:[.25,.72,1.0],4:[.09,1.0,.75],6:[.93,.43,1.0]}
    tri_data=[]; line_data=[]
    for face in faces.values():
        v=standard(face); center=normalized(v.sum(axis=0))
        # angular appearance only; finite face center and normal calculated exactly from vertices
        if center[3]>460: continue
        # Minkowski normal from 3 spans. Metric normal is covector times signature.
        _,_,vh=np.linalg.svd(v[:3]); n=vh[-1]*np.array([1,1,1,-1])
        n/=max(1e-12,np.sqrt(abs(np.dot(n[:3],n[:3])-n[3]**2)))
        col=pal[len(face)]
        attr=np.r_[center,n,col]
        for j in range(1,len(v)-1):
            for p in [v[0],v[j],v[j+1]]: tri_data.append(np.r_[p,attr])
    for a,b in sorted(edges):
        v=standard([a,b]); center=normalized(v.sum(axis=0))
        if center[3]>460: continue
        tangent=(v[1]-v[0])/np.sqrt(14.)
        attr=np.r_[center,tangent,[.44,.88,1.0]]
        for p in v: line_data.append(np.r_[p,attr])
    triangles=np.asarray(tri_data,np.float32); lines=np.asarray(line_data,np.float32)
    stats=dict(witness='adjacent-two-cap A',root_chart_count=len(selected),full_two_step_chart_count=len(charts),root_cosh_cutoff=maxroot,
      local_cells=len(local_cells), local_faces=len(local_faces), cell_count=len(cells), face_count=len(faces), edge_count=len(edges),
      polygon_counts=dict(Counter(map(len,faces.values()))), triangles=len(triangles)//3, rendered_edges=len(lines)//2,
      exact_metric_checks=True)
    print(stats,flush=True); np.savez_compressed(cache,triangles=triangles,lines=lines,stats=json.dumps(stats))
    return triangles,lines,stats

# OpenGL via EGL pbuffer, no browser or lingering renderer required.
P=C.c_void_p; U=C.c_uint; IN=C.c_int; F32=C.c_float
class GL:
    def __init__(self,size):
        e=self.e=C.CDLL('libEGL.so.1'); self.g=C.CDLL('libGL.so.1'); self.size=size
        def ef(n,r,args):
            f=getattr(e,n); f.restype=r; f.argtypes=args; return f
        get=ef('eglGetPlatformDisplay',P,[U,P,P]); self.display=get(0x31DD,None,None)
        init=ef('eglInitialize',U,[P,P,P]); maj=IN(); min=IN(); assert init(self.display,C.byref(maj),C.byref(min))
        assert ef('eglBindAPI',U,[U])(0x30A2)
        cfg=P(); count=IN()
        attrs=(IN*15)(0x3033,1,0x3040,8,0x3024,8,0x3023,8,0x3022,8,0x3021,8,0x3038,0,0)
        assert ef('eglChooseConfig',U,[P,P,P,IN,P])(self.display,attrs,C.byref(cfg),1,C.byref(count)) and count.value
        pb=(IN*5)(0x3057,size,0x3056,size,0x3038)
        self.surface=ef('eglCreatePbufferSurface',P,[P,P,P])(self.display,cfg,pb)
        ctxattrs=(IN*7)(0x3098,3,0x30FB,3,0x30FD,1,0x3038)
        self.context=ef('eglCreateContext',P,[P,P,P,P])(self.display,cfg,None,ctxattrs)
        assert self.surface and self.context
        self.makecurrent=ef('eglMakeCurrent',U,[P,P,P,P]); assert self.makecurrent(self.display,self.surface,self.surface,self.context)
        self.destroycontext=ef('eglDestroyContext',U,[P,P]); self.destroysurface=ef('eglDestroySurface',U,[P,P]); self.terminate=ef('eglTerminate',U,[P])
        self.f('glGetString',C.c_char_p,[U]); print('renderer',self.glGetString(0x1F01),flush=True)
        for n,r,a in [
            ('glCreateShader',U,[U]),('glShaderSource',None,[U,IN,P,P]),('glCompileShader',None,[U]),('glGetShaderiv',None,[U,U,P]),('glGetShaderInfoLog',None,[U,IN,P,P]),
            ('glCreateProgram',U,[]),('glAttachShader',None,[U,U]),('glLinkProgram',None,[U]),('glGetProgramiv',None,[U,U,P]),('glGetProgramInfoLog',None,[U,IN,P,P]),('glUseProgram',None,[U]),
            ('glGenBuffers',None,[IN,P]),('glBindBuffer',None,[U,U]),('glBufferData',None,[U,C.c_ssize_t,P,U]),('glGenVertexArrays',None,[IN,P]),('glBindVertexArray',None,[U]),
            ('glVertexAttribPointer',None,[U,IN,U,C.c_ubyte,IN,P]),('glEnableVertexAttribArray',None,[U]),('glGetUniformLocation',IN,[U,C.c_char_p]),('glUniformMatrix4fv',None,[IN,IN,C.c_ubyte,P]),('glUniform1f',None,[IN,F32]),('glUniform1i',None,[IN,IN]),
            ('glViewport',None,[IN,IN,IN,IN]),('glEnable',None,[U]),('glDisable',None,[U]),('glBlendFunc',None,[U,U]),('glClearColor',None,[F32,F32,F32,F32]),('glClear',None,[U]),('glLineWidth',None,[F32]),
            ('glDrawArrays',None,[U,IN,IN]),('glReadPixels',None,[IN,IN,IN,IN,U,U,P]),('glPixelStorei',None,[U,IN]),
            ('glGetError',U,[])
        ]: self.f(n,r,a)
    def f(self,n,r,a):
        f=getattr(self.g,n); f.restype=r; f.argtypes=a; setattr(self,n,f)
    def shader(self,typ,source):
        s=self.glCreateShader(typ); char=C.c_char_p(source.encode()); self.glShaderSource(s,1,C.byref(char),None); self.glCompileShader(s)
        ok=IN(); self.glGetShaderiv(s,0x8B81,C.byref(ok))
        if not ok.value:
            msg=C.create_string_buffer(4096); self.glGetShaderInfoLog(s,4096,None,msg); raise RuntimeError(msg.value.decode())
        return s
    def program(self,vs,fs):
        p=self.glCreateProgram()
        for typ,s in [(0x8B31,vs),(0x8B30,fs)]: self.glAttachShader(p,self.shader(typ,s))
        self.glLinkProgram(p); ok=IN(); self.glGetProgramiv(p,0x8B82,C.byref(ok)); assert ok.value
        return p
    def mesh(self,a):
        a=np.ascontiguousarray(a,np.float32); vao=U(); buf=U(); self.glGenVertexArrays(1,C.byref(vao)); self.glBindVertexArray(vao.value)
        self.glGenBuffers(1,C.byref(buf)); self.glBindBuffer(0x8892,buf.value)
        self.glBufferData(0x8892,a.nbytes,a.ctypes.data,0x88E4)
        for i,n in [(0,4),(1,4),(2,4),(3,3)]:
            self.glEnableVertexAttribArray(i); self.glVertexAttribPointer(i,n,0x1406,0,60,P(16*i))
        return vao.value,len(a)
    def close(self):
        self.makecurrent(self.display,None,None,None); self.destroycontext(self.display,self.context); self.destroysurface(self.display,self.surface); self.terminate(self.display)

VS='''#version 330
layout(location=0) in vec4 p;
layout(location=1) in vec4 center;
layout(location=2) in vec4 normal;
layout(location=3) in vec3 color;
uniform mat4 view;
uniform int layer;
uniform float focal;
flat out vec3 rgb;
flat out float fade;
out vec4 local;
void main(){
    vec4 x=view*p;
    vec4 c=view*center;
    vec4 n=view*normal;
    float d=acosh(max(1.0,c.w));
    // clip at a tiny positive Klein z; far is 1.001 outside the ball.
    float near=.006, far=1.001;
    gl_Position=vec4(focal*x.x,focal*x.y,((far+near)/(far-near))*x.z-2.*far*near/(far-near)*x.w,x.z);
    local=x;
    fade=exp(-.20*d)*exp(-pow(max(0.,d-4.6)*.8,2.));
    // Suppress singular visibility at exact observer/plane incidences.
    float closest=layer==0?abs(asinh(n.w)):acosh(max(1.,sqrt(max(1.,c.w*c.w-n.w*n.w))));
    if(layer==0 || d<3.) fade*=smoothstep(0.,layer==0?.45:.26,closest);
    // Soft directional lighting derived from the geometric supporting plane.
    float diffuse=.32+.68*abs(dot(normalize(n.xyz+vec3(.0001)),normalize(vec3(.33,.61,-.72))));
    rgb=color*(layer==0?diffuse:1.);
}'''
FS='''#version 330
flat in vec3 rgb;
flat in float fade;
in vec4 local;
uniform int layer;
out vec4 outColor;
void main(){
    // Deliberately transparent diagram: every true polygon remains visible.
    float w=local.w/sqrt(max(.0001,local.w*local.w-dot(local.xyz,local.xyz)));
    float d=acosh(max(1.,w));
    float f=exp(-.20*d);
    if(layer==0){ outColor=vec4(rgb,fade*f*.26);}
    else if(layer==1){outColor=vec4(rgb,fade*f*.36);}
    else{outColor=vec4(rgb,fade*f*1.65);}
}'''

def unit(v): return v/np.linalg.norm(v)
def camera(t):
    th=2*np.pi*(t%1.0)
    # Closed, continuously advancing path on a small noncontracted hyperbolic ring.
    # Camera direction follows tangent and gazes slightly toward the inner cell.
    n=unit(np.array([math.cos(th),math.sin(th),.26*math.sin(2*th)]))
    r=1.03+.17*math.sin(2*th+.35)
    c,s=np.cosh(r),np.sinh(r)
    boost=np.eye(4); boost[:3,:3]+=(c-1)*np.outer(n,n); boost[:3,3]=-s*n; boost[3,:3]=-s*n; boost[3,3]=c
    forward=unit(np.array([-math.sin(th),math.cos(th),.22*math.cos(2*th)])-.23*n)
    right=unit(np.cross(forward,[0,0,1])); up=unit(np.cross(right,forward))
    frame=np.eye(4); frame[:3,:3]=np.stack([right,up,forward])
    return frame@boost

def main():
    a=argparse.ArgumentParser(); a.add_argument('--size',type=int,default=1080); a.add_argument('--fps',type=int,default=60); a.add_argument('--seconds',type=int,default=12); a.add_argument('--still',type=float); a.add_argument('--root-cosh',type=int,default=22); args=a.parse_args()
    tri,lines,stats=geometry(ROOT/f'interior-geometry-{args.root_cosh}.npz',args.root_cosh)
    g=GL(args.size); p=g.program(VS,FS); m0,n0=g.mesh(tri); m1,n1=g.mesh(lines); g.glUseProgram(p)
    mv=g.glGetUniformLocation(p,b'view'); la=g.glGetUniformLocation(p,b'layer'); fo=g.glGetUniformLocation(p,b'focal')
    g.glUniform1f(fo,1.04); g.glViewport(0,0,args.size,args.size); g.glEnable(0x0BE2); g.glBlendFunc(0x0302,1)
    g.glEnable(0x0B20); g.glPixelStorei(0x0D05,1)
    fb=np.empty((args.size,args.size,3),np.uint8)
    yy,xx=np.mgrid[-1:1:complex(args.size),-1:1:complex(args.size)]; vig=1-.30*np.minimum(1,(xx*xx+yy*yy)*.6)
    def frame(t):
        view=np.ascontiguousarray(camera(t),np.float32)
        g.glUniformMatrix4fv(mv,1,1,view.ctypes.data)
        g.glClearColor(.006,.013,.025,1.); g.glClear(0x4000)
        g.glBindVertexArray(m0); g.glUniform1i(la,0); g.glDrawArrays(4,0,n0)
        g.glBindVertexArray(m1); g.glUniform1i(la,1); g.glLineWidth(4.); g.glDrawArrays(1,0,n1)
        g.glUniform1i(la,2); g.glLineWidth(1.5); g.glDrawArrays(1,0,n1)
        g.glReadPixels(0,0,args.size,args.size,0x1907,0x1401,fb.ctypes.data)
        assert not g.glGetError()
        # Smooth gamma lifting and a barely perceptible optical vignette.
        out=np.minimum(255,np.maximum(0,255*(fb[::-1].astype(np.float32)/255)**.74*vig[...,None])).astype(np.uint8)
        return out
    if args.still is not None:
        out=frame(args.still); Image.fromarray(out).save(ROOT/f'interior-still-{args.still:.3f}.png'); g.close(); return
    outpath=ROOT/'Census - Interior - preview.mp4'
    proc=subprocess.Popen(['ffmpeg','-y','-loglevel','error','-f','rawvideo','-pix_fmt','rgb24','-s',f'{args.size}x{args.size}','-r',str(args.fps),'-i','-','-c:v','libx264','-threads','3','-preset','fast','-crf','17','-pix_fmt','yuv420p','-colorspace','bt709','-color_primaries','bt709','-color_trc','bt709','-bsf:v','h264_metadata=colour_primaries=1:transfer_characteristics=1:matrix_coefficients=1','-movflags','+faststart',str(outpath)],stdin=subprocess.PIPE)
    start=time.monotonic()
    try:
        for k in range(args.seconds*args.fps):
            out=frame(k/(args.seconds*args.fps))
            if k==0: first=out.copy()
            proc.stdin.write(out.tobytes())
            if k%60==0: print(k,'elapsed',round(time.monotonic()-start,1),flush=True)
        seam=frame(1.)
        assert np.array_equal(first,seam)
        proc.stdin.close(); assert proc.wait()==0
        stats.update(frames=args.seconds*args.fps,fps=args.fps,resolution=args.size,exact_loop_endpoint_pixels=True)
        (ROOT/'interior-verification.json').write_text(json.dumps(stats,indent=2))
    finally:
        if proc.poll() is None: proc.terminate(); proc.wait()
        g.close()
if __name__=='__main__': main()

