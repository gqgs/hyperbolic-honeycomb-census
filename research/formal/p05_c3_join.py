"""Join the original chart-3 cofactor proofs, including both 100-member edge
branches, into one conditional derivation. Shared antecedents need appear only
once. The binary output is independently replayed by p05_c3_replay_word.py."""
from array import array
from collections import Counter
from itertools import combinations
from pathlib import Path
import argparse,json,lzma,time
from dead_options_rup import code
from p05_c3_cadical import arena
from p05_c3_minrup import compile as compile_trace
from p05_chart2_minimize import bits
from three_cap_positive import table_data

from p05_c3_wire import MAGIC,vint,integer

def geom_table(folder,bank):
    _,b=arena(folder,bank)
    meta=array('I')
    for l in bank.read_text().splitlines():
        side,i,*_=map(int,l.split());meta.append(3+side+8*i)
    with (folder/'p0_5.compact.facts').open() as f:
        for l in f:
            tag,h=json.loads(l)
            if tag=='block':continue
            meta.append({'row':0,'clash':1,'path':2}[tag]+8*h)
    assert len(meta)==len(b)
    def get(j):
        tag=meta[j]%8;h=meta[j]//8
        if tag<3:return (['row','clash','path'][tag],h),list(map(int,b[j].split()[:-1]))
        return ('bank',tag-3,h),list(map(int,b[j].split()[:-1]))
    return get
class Graph:
    def __init__(self):
        self.word=[];self.proof=[];self.known={};self.sources=[]
        self.lit=[1<<i for i in range(1056)]
    def add(self,w,p):
        i=self.known.get(w)
        if i is None:
            i=len(self.word);self.known[w]=i;self.word.append(w);self.proof.append(p)
            self.sources.append(p[0]!=6)
        return i
    def subset(self,c,w):
        got=self.known.get(w)
        if got is not None:return got
        # A proved strictly stronger short clause can replace this antecedent.
        for v in c:
            got=self.known.get(self.lit[v])
            if got is not None:return got
        if len(c)>2:
            for a,b in combinations(c,2):
                got=self.known.get(self.lit[a]|self.lit[b])
                if got is not None:return got
        if 3<len(c)<=14:
            for a,b,d in combinations(c,3):
                got=self.known.get(self.lit[a]|self.lit[b]|self.lit[d])
                if got is not None:return got
        return None
    def consequence(self,c,units,last):
        w=sum(self.lit[k] for k in set(c))
        hit=self.subset(c,w)
        if hit is not None:return hit
        # Recompute the backwards reason slice against the stronger predecessors.
        dead={v:None for v in c};dw=w;why={};fin=None
        for k,_ in (*units,(last,None)):
            src=self.word[k];free=src&~dw
            if not free:fin=k;break
            if free&(free-1):raise ValueError(('local implication ceased to be unit',c,k))
            v=free.bit_length()-1
            if v^1 not in dead:
                why[k]=(v,[(z,dead[z]) for z in bits(src&~free)])
                dead[v^1]=k;dw|=self.lit[v^1]
        if fin is None:raise ValueError('no endpoint conflict')
        use=set();prem=set();todo=[(z,dead[z]) for z in bits(self.word[fin])]
        while todo:
            z,k=todo.pop()
            if k is None:prem.add(z)
            elif k not in use:use.add(k);todo.extend(why[k][1])
        post=sum(self.lit[z] for z in prem)
        got=self.subset(sorted(prem),post)
        if got is not None:return got
        hints=[(k,why[k][0]) for k in why if k in use]
        return self.learn(post,hints,fin)
    def learn(self,w,units,last):
        out=bytearray(b'\x06');out+=vint(len(units))
        for k,v in units:out+=vint(k*2048+v)
        out+=vint(last);return self.add(w,bytes(out))
    def original(self,h,c):
        w=sum(self.lit[z] for z in set(c));hit=self.subset(c,w)
        if hit is not None:return hit
        typ=h[0]
        if typ=='bank':p=bytes([3+h[1]])+vint(h[2])
        elif typ=='forbidden':p=b'\x05'+vint(h[1])
        else:p=bytes([{'row':0,'clash':1,'path':2}[typ]])+vint(h[1])
        return self.add(w,p)
    def absorb(self,doc):
        refs=[]
        for h,c in doc['rows']:
            if h[0]!='rup':j=self.original(h,c)
            else:j=self.consequence(c,[(refs[k],x) for k,x in h[1]],refs[h[2]])
            refs.append(j)
        for k,s in doc['goals']:
            want=sum(self.lit[2*i] for i in s);got=refs[k]
            if self.word[got]&~want:raise ValueError('lost goal')
            if want!=self.word[got]:self.learn(want,[],got)
    def save(self,path,root):
        import io
        live=set();stack=[root]
        def old(k):
            f=io.BytesIO(self.proof[k]);assert f.read(1)==b'\x06'
            count=integer(f);hs=[integer(f) for _ in range(count)];return hs,integer(f)
        while stack:
            k=stack.pop()
            if k in live:continue
            live.add(k)
            if not self.sources[k]:
                hs,fin=old(k);stack.extend(v//2048 for v in hs);stack.append(fin)
        order=sorted(k for k in live if self.sources[k])+sorted(k for k in live if not self.sources[k])
        ren={k:j for j,k in enumerate(order)};ct=Counter();hints=0
        with lzma.open(path,'wb',preset=3) as f:
            f.write(MAGIC+vint(len(order))+vint(ren[root]))
            for k in order:
                f.write(vint(self.word[k]));p=self.proof[k];ct[p[0]]+=1
                if p[0]!=6:f.write(p);continue
                hs,fin=old(k);hints+=len(hs)+1
                f.write(b'\x06'+vint(len(hs)))
                for v in hs:f.write(vint(ren[v//2048]*2048+v%2048))
                f.write(vint(ren[fin]))
        return len(order),sorted(ct.items()),hints
def main():
    a=argparse.ArgumentParser();a.add_argument('out',type=Path)
    a.add_argument('--work',type=Path,default=Path('.p05-c3-rup'));a.add_argument('--folder',type=Path,default=Path('.trivial-search'))
    p=a.parse_args();w=p.work
    bank=w/'bank';lookup=geom_table(p.folder,bank);g=Graph();t=time.monotonic()
    roots=list((w/'cozero').glob('*.trace.xz'))+list((w/'copos').glob('*.trace.xz'))+list((w/'extra').glob('*.trace'))
    if len(roots)!=127:raise ValueError(('frontier expected 127 inputs',len(roots)))
    roots+=list((w/'singles').glob('*.trace'))
    roots.sort(key=lambda f:(int('copos' in f.parts or f.name.startswith('53x3')),f.stat().st_size,f.name))
    for j,file in enumerate(roots):
        doc=compile_trace([file],bank,p.folder,lookup=lookup);g.absorb(doc)
        if j%10==0:print('joined',j+1,'nodes',len(g.word),'seconds',round(time.monotonic()-t),flush=True)
    rows=table_data('p0_5')[-2]
    single={}
    for line in bank.read_text().splitlines():
        side,k,*o=map(int,line.split())
        if len(o)==1:single[o[0]]=(side,k)
    for i in (48,94,113,182,322):
        if i in single:
            side,k=single[i];g.original(['bank',side,k],[2*i])
        elif g.subset([2*i],g.lit[2*i]) is None:raise ValueError(('missing global exclusion',i))
    def rowcut(s,j):
        neg=[2*i for i in s];ws=sum(g.lit[k] for k in neg);row=rows[j]
        earlier=[]
        for i in row:
            want=ws|g.lit[2*i];found=g.subset(neg+[2*i],want)
            if found is None:raise ValueError(('missing case',s,i))
            earlier.append((found,2*i))
        r=g.original(('row',j),[2*i+1 for i in row]);answer=g.consequence(neg,earlier,r)
        return answer if g.word[answer]==ws else g.learn(ws,[],answer)
    for v in (95,97):
        rowcut([3,49,v,323],15);rowcut([3,49,v],12)
    rowcut([3,49],4);root=rowcut([3],2)
    print('terminal archive',g.save(p.out,root),'compressed bytes',p.out.stat().st_size,'elapsed',round(time.monotonic()-t),flush=True)
if __name__=='__main__':main()
