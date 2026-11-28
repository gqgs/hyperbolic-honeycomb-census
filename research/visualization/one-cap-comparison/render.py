"""Synchronized Poincaré-ball comparison of the two exact one-cap fixtures."""
import argparse, math, subprocess,time
from pathlib import Path
import numpy as np
from PIL import Image,ImageDraw,ImageFont
HERE=Path(__file__).parent
FONT='/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf'
BOLD='/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf'
def smooth(a,b,t):
    x=np.clip((t-a)/(b-a),0,1);return x*x*(3-2*x)
def rotate(a):
    n=np.array([.25,.86,.45]);n/=np.linalg.norm(n)
    K=np.array([[0,-n[2],n[1]],[n[2],0,-n[0]],[-n[1],n[0],0]])
    init=np.array([[1,0,0],[0,math.cos(.26),-math.sin(.26)],[0,math.sin(.26),math.cos(.26)]])
    return (np.eye(3)+np.sin(a)*K+(1-np.cos(a))*(K@K))@init
def project(x):return x[...,:3]/(1+x[...,3:])
class Film:
    def __init__(self,size):
        self.S=size;self.K=size/1080
        z=np.load(HERE/'geometry.npz')
        self.link=z['link'];self.tris=z['link_faces']
        self.data=[{k:project(z[k+str(e)]) for k in ('edges','root','tested','continuation')} for e in range(2)]
        self.faces=[{k:project(z['faces'+str(e)+'_'+str(k)]) for k in (3,4,6)} for e in range(2)]
        self.colors=[(116,220,220),(116,220,220)];self.fonts={}
        y,x=np.mgrid[:size,:size];x=x/size;y=y/size
        v=np.exp(-((x-.5)**2+(y-.52)**2)*5)
        self.bg=np.stack([4+7*v,8+9*v,15+15*v],-1).astype('uint8')
        self.linkkind=[]
        for tri in self.tris:
            # spatial normalized ray dot times 81 gives 72,63,54.
            dots=sorted(round(float(np.dot(self.link[a],self.link[b])*81)) for a,b in ((tri[0],tri[1]),(tri[0],tri[2]),(tri[1],tri[2])))
            self.linkkind.append(tuple(dots))
        assert set(self.linkkind)=={(72,72,72),(54,54,72),(54,54,63)}
    def font(self,n,bold=False):
        key=n,bold
        if key not in self.fonts:self.fonts[key]=ImageFont.truetype(BOLD if bold else FONT,max(1,round(n*self.K)))
        return self.fonts[key]
    def pos(self,x,y):return (round(x*self.K),round(y*self.K))
    def frame(self,t):
        S,K=self.S,self.K;im=Image.fromarray(self.bg.copy());d=ImageDraw.Draw(im,'RGBA')
        t=t%1
        a=2*np.pi*t;rot=rotate(a)
        world=float(smooth(.12,.28,t)*(1-smooth(.80,.96,t)))
        link=1-world
        emph=float(smooth(.33,.45,t)*(1-smooth(.76,.85,t)))
        for e,cx in enumerate((274,806)):
            cy=515;R=245
            c=np.array([cx*K,cy*K]);rad=R*K
            def xy(v):return np.rint(c+rad*v[:,:2]*[1,-1]).astype(int).ravel().tolist()
            d.ellipse((round(c[0]-rad),round(c[1]-rad),round(c[0]+rad),round(c[1]+rad)),outline=(71,100,130,155),width=max(1,round(K*1.8)))
            if world>.002:
                # Actual finite-patch cell faces, geodesic boundaries.
                pal={3:np.array([37,203,184]),4:np.array([247,157,78]),6:np.array([133,94,229])}
                entries=[]
                for k,pa in self.faces[e].items():
                    qf=pa@rot.T;cq=qf.mean(1);r=np.linalg.norm(cq,axis=1)
                    normal=np.cross(qf[:,1]-qf[:,0],qf[:,-1]-qf[:,0])
                    normal/=np.maximum(np.linalg.norm(normal,axis=1,keepdims=True),1e-10)
                    shade=.55+.45*np.abs(normal@np.array([.3,.55,.78]))
                    alpha=world*(8+24*(cq[:,2]+1)/2)*np.clip(1-r,0,1)**.33
                    colors=(pal[k][None,:]*shade[:,None]).astype(int)
                    for j in range(len(qf)):
                        if alpha[j]>=3:entries.append((cq[j,2],qf[j],tuple(colors[j])+(int(alpha[j]),)))
                for _,poly,clr in sorted(entries,key=lambda row:row[0]):
                    d.polygon(xy(poly),fill=clr)
                q=self.data[e]['edges']@rot.T
                r=np.linalg.norm(q.mean(axis=1),axis=1)
                depth=q[:,:,2].mean(axis=1)
                # draw distant network subdued and central edges brighter.
                for j in np.argsort(depth):
                    z=(depth[j]+1)/2
                    alpha=int(world*(35+93*z)*(1-.60*r[j]))
                    if alpha<5:continue
                    color=(int(80+62*z),int(151+66*z),int(173+65*z),alpha)
                    d.line(xy(q[j]),fill=color,width=max(1,round(K*(1.05 if r[j]>.72 else 1.65))),joint='curve')
                root=self.data[e]['root']@rot.T
                for j in np.argsort(root[:,:,2].mean(axis=1)):
                    d.line(xy(root[j]),fill=(120,225,225,int((55+30*(root[j,:,2].mean()+1))*world)),width=max(1,round(1.7*K)),joint='curve')
                # Amber marks the tested edge; ivory shows the actual straight continuation.
                if emph>.002:
                    for p in self.data[e]['continuation']@rot.T:
                        d.line(xy(p),fill=(240,230,183,int(237*emph)),width=max(2,round(K*3.0)),joint='curve')
                    for p in self.data[e]['tested']@rot.T:
                        d.line(xy(p),fill=(255,169,67,int(255*emph)),width=max(2,round(K*4.0)),joint='curve')
                    rr=4*K
                    d.ellipse((c[0]-rr,c[1]-rr,c[0]+rr,c[1]+rr),fill=(252,242,211,int(255*emph)))
            if link>.002:
                q=self.link@rot.T
                # Same common 56-triangle spherical vertex link in both panels.
                colors={(72,72,72):np.array([46,214,196]),(54,54,72):np.array([160,122,229]),(54,54,63):np.array([239,174,94])}
                for j in np.argsort(q[self.tris][:,:,2].mean(axis=1)):
                    p=q[self.tris[j]]*.78
                    z=(q[self.tris[j],2].mean()+1)/2
                    color=colors[self.linkkind[j]]
                    rgba=tuple(map(int,color*(.48+.45*z)))+(int(185*link*(.55+.45*z)),)
                    d.polygon(xy(p),fill=rgba)
                    d.line(xy(np.vstack([p,p[0]])),fill=(210,231,240,int(190*link*(.45+.55*z))),width=max(1,round(1.4*K)),joint='curve')
            label=f'WORLD {e+1}'
            d.text(self.pos(cx,794),label,font=self.font(24,True),fill=(167,220,229,255),anchor='mm')
            if emph>.005:
                d.text(self.pos(cx,858),str(0 if e==0 else 6),font=self.font(52,True),fill=(255,176,77,int(255*emph)),anchor='mm')
                d.text(self.pos(cx,901),'asymmetric edges / vertex',font=self.font(19),fill=(202,214,225,int(255*emph)),anchor='mm')
        d.text(self.pos(540,72),'ONE LINK, TWO WORLDS',font=self.font(37,True),fill=(228,242,249,255),anchor='mm')
        d.line([self.pos(198,103),self.pos(882,103)],fill=(93,129,163,130),width=max(1,round(K)))
        d.text(self.pos(540,145),'Hyperbolic honeycombs · cosh ℓ = 8',font=self.font(24),fill=(151,181,200,255),anchor='mm')
        if emph>.001:
            d.text(self.pos(540,963),'Gold: asymmetric edge · Ivory: straight continuation',font=self.font(22),fill=(243,197,131,int(255*emph)),anchor='mm')
        if link>.001:
            d.text(self.pos(540,963),'Same vertex link · 30 directions · 56 spherical triangles',font=self.font(22),fill=(184,211,224,int(255*link)),anchor='mm')
        d.text(self.pos(540,1030),'GEOMETRODYNAMIK',font=self.font(17,True),fill=(113,143,166,255),anchor='mm')
        return im
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--size',type=int,default=1080);p.add_argument('--fps',type=int,default=60);p.add_argument('--duration',type=int,default=14);p.add_argument('--render',action='store_true');a=p.parse_args()
    f=Film(a.size)
    for j,t in enumerate((0,.18,.3,.48,.65,.9,1)):
        f.frame(t).save(HERE/f'qa-{a.size}-{j}.png')
    assert f.frame(0).tobytes()==f.frame(1).tobytes()
    if a.render:
        dest=HERE/('One Link Two Worlds - 4K60.mp4' if a.size>1080 else 'One Link Two Worlds - preview.mp4')
        cmd=['ffmpeg','-y','-v','error','-f','rawvideo','-pix_fmt','rgb24','-s',f'{a.size}x{a.size}','-r',str(a.fps),'-i','-','-an','-c:v','libx264','-threads','3','-preset','fast','-crf','17','-pix_fmt','yuv420p','-colorspace','bt709','-color_trc','bt709','-color_primaries','bt709','-movflags','+faststart',str(dest)]
        proc=subprocess.Popen(cmd,stdin=subprocess.PIPE);n=a.duration*a.fps
        for i in range(n):
            proc.stdin.write(f.frame(i/n).tobytes())
            if i%120==0:print('frame',i,flush=True)
        proc.stdin.close();assert proc.wait()==0
