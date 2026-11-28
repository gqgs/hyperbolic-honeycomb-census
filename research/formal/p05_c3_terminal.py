"""Bounded original p0_5 chart-3 terminal replay. The arithmetic pages depend
only on BitRup and the actual integer word bank. The geometric pages prove the
meaning of the initial words. They meet only in the final natural-number bound.
Use separate --phase arithmetic / geometry workers, optionally disjoint
--start/--stop page intervals. Receipts include transitive source digests."""
from pathlib import Path
import argparse,fcntl,hashlib,json,lzma,os,shutil,subprocess,time
from p05_c3_wire import MAGIC,integer
from p05_c3_words import listcode
from p05_chart2_dag import packed_function,tree,pack
from p05_chart2_minimize import bits
from p05_chart2_zeros import HERE,lean_env
from three_cap_positive import table_data
PREFIX='P05C3Terminal'
NS='Census.P05C3Rup.Word.Terminal'
def decode(packet):
    words=[];orig=[];learn=[];bans=set()
    with lzma.open(packet,'rb') as f:
        if f.read(len(MAGIC))!=MAGIC:raise ValueError('bad packet')
        size,root=integer(f),integer(f)
        for j in range(size):
            w=integer(f);tag=f.read(1)[0];words.append(w)
            if tag==6:
                ct=integer(f);hs=[integer(f) for _ in range(ct)];fin=integer(f)
                if fin>=j or any(k//2048>=j for k in hs):raise ValueError('forward RUP reference')
                learn.append((hs,fin))
            else:
                if learn:raise ValueError('original after RUP')
                h=integer(f);orig.append((tag,h))
                if tag==5:bans.add(h)
        if f.read(1) or words[root]!=64:raise ValueError('wrong target or archive length')
    return words,orig,learn,sorted(bans),root
def generate(packet,out,fast_from=None):
    out.mkdir(parents=True,exist_ok=True);dep={};groups={'arithmetic':[],'geometry':[]}
    def put(m,imports,lines=None,body=None):
        if body is None:
            body='\n'.join([*('import '+k for k in imports),'namespace '+NS,
                'open Census.BitRup','set_option Elab.async false','set_option maxHeartbeats 0','set_option maxRecDepth 50000',
                *lines,'end '+NS,''])
        path=out/(m+'.lean')
        if not path.is_file() or path.read_text()!=body:
            tmp=out/(m+'.lean.new'+str(os.getpid()));tmp.write_text(body);tmp.replace(path)
        dep[m]=imports;return m
    lite=put('P05C3Byte',['BitRup'],body=(HERE/'P05C3Byte.lean').read_text())
    words,orig,proof,bans,goal=decode(packet);first=len(orig);size=len(words);n=len(bans)
    if n!=3096:raise ValueError('unexpected candidate population')
    def funcs(name,vals,chunk):
        return packed_function(name,vals,0,chunk,'Census.P05C3Byte.')
    def table(label,vals,chunk=8,span=2048):
        parts=[];branch=[]
        for a in range(0,len(vals),span):
            f=label+'p'+str(a//span)
            parts.append(put(PREFIX+f.capitalize(),[lite],funcs(f,vals[a:a+span],chunk)))
            branch.append((a//span,f+' (i%'+str(span)+')'))
        return put(PREFIX+label.capitalize(),parts,[f'def {label} (i : Nat) := '+tree(branch,'(i/'+str(span)+')')])
    bank=table('word',words)
    raw=[];tags=[];numbers={m:i for i,m in enumerate(bans)}
    for j,(tag,x) in enumerate(orig):
        cl=list(bits(words[j]))
        if tag==2:cl=[k for k in reversed(cl) if k%2==0]+[k for k in cl if k%2]
        raw.append(listcode(cl));tags.append(tag+8*(numbers[x] if tag==5 else x))
    rawT=table('rawCode',raw);hint=table('hint',tags,32);bT=table('keyCode',[listcode(list(bits(m))) for m in bans])
    rowm=[sum(1<<i for i in r) for r in table_data('p0_5')[-2]]
    base=put(PREFIX+'Setup',['P05C3Words',bank,rawT,hint,bT],['open TrivialMask TrivialChain.p0_5',
        'def raw (i : Nat) := unpack (rawCode i)','def keys (i : Nat) := unpack (keyCode i)',
        'def rowMasks : List Nat := ['+','.join(map(hex,rowm))+']',
        'theorem rowEq : rowMasks=problem.rows.map mask := by decide +kernel',
        f'def sourceTest (i : Nat) := init word raw keys {n} hint i',
        'def completeKey (j : Nat) := DirectTreeUpper.hits rowMasks (mask (keys j))'])
    def combine(parts,tag,pred,fn):
        lines=[]
        while len(parts)>1:
            nxt=[]
            for k in range(0,len(parts),2):
                i,s,u=parts[k]
                if k+1==len(parts):nxt.append((i,s,u));continue
                j,t,v=parts[k+1];assert i+s==j
                h=f'{tag}{i}n{s+t}';lines.append(f'theorem {h} : {pred} {i} {s+t} := {fn} {u} {v}')
                nxt.append((i,s+t,h))
            parts=nxt
        return lines,parts[0]
    def collect(modules,spans,tag,pred,fn):
        ix=0
        while len(modules)>1:
            outmods=[];outsp=[]
            for k in range(0,len(modules),16):
                ms=modules[k:k+16];sp=spans[k:k+16]
                if len(ms)==1:outmods.append(ms[0]);outsp.append(sp[0]);continue
                lines,s=combine(sp,tag,pred,fn);outsp.append(s)
                outmods.append(put(PREFIX+tag+'Join'+str(ix)+'x'+str(k),ms,lines))
            modules,spans=outmods,outsp;ix+=1
        return modules[0],spans[0][2]
    def basic(name,test,start,end,chunk,bulk):
        modules=[];parts=[];pred=f'Span (fun j => {test} j=true)'
        for i in range(start,end,bulk):
            stop=min(i+bulk,end);lines=[];sp=[]
            for j in range(i,stop,chunk):
                ct=min(chunk,stop-j);u=f'{name}{j}n{ct}'
                lines.append(f'theorem {u} : {pred} {j} {ct} := span (by decide +kernel)');sp.append((j,ct,u))
            extra,part=combine(sp,name,pred,'join');parts.append(part)
            if name=='G' and fast_from is not None and i>=fast_from:
                fast=[]
                for j in range(i,stop,chunk):
                    ct=min(chunk,stop-j);u=f'{name}{j}n{ct}'
                    fast.extend([f'theorem {u} : {pred} {j} {ct} := by',
                        f'  have q : Span (fun k => Census.P05FastPaths.quick word raw keys {n} hint k=true) {j} {ct} := span (by decide +kernel)',
                        '  intro k lo hi', '  simpa only [Census.P05FastPaths.quick_eq,sourceTest] using q k lo hi'])
                # P05FastPaths is an external semantic prerequisite, like P05C3Words.
                # Its import is included in the source digest. The setup remains this
                # page's only generated prerequisite, including across resumptions.
                mod=put(PREFIX+name+str(i),[base],fast+extra)
                dest=out/(mod+'.lean')
                initial=dest.read_text().replace('import '+base+'\n','import '+base+'\nimport P05FastPaths -- shared geometric interpreter\n',1)
                staged=out/(mod+'.lean.new'+str(os.getpid()));staged.write_text(initial);staged.replace(dest)
            else:mod=put(PREFIX+name+str(i),[base],lines+extra)
            modules.append(mod)
            groups['geometry'].append(mod)
        return collect(modules,parts,name,pred,'join')
    keyRoot,keyth=basic('K','completeKey',0,n,8,128)
    geomRoot,geomth=basic('G','sourceTest',0,first,8,192)
    mods=[];spans=[];width=(size-1).bit_length()+11;length=192
    for a in range(0,len(proof),length):
        vals=proof[a:a+length];i=first+a;form=[];zs=[]
        for hs,end in vals:
            if len(hs)>=1024:raise ValueError('hint count overflow')
            form.append(len(hs)+1024*end);zs.append(pack(hs,width))
        d='r'+str(i);shape='f'+str(i);fn='t'+str(i)
        ls=funcs(d,zs,2)+funcs(shape,form,8)+[
            f'def {fn} (j : Nat) : Step := let i:=j-{i}; let tag:={shape} i; '+
            f'⟨Census.P05C3Byte.digits {1<<width} (tag%1024) ({d} i),tag/1024⟩']
        parts=[];pr='Census.P05C3Byte.Region word'
        for j in range(i,i+len(vals),8):
            left=min(8,i+len(vals)-j);th=f'R{j}n{left}'
            ls.append(f'theorem {th} : {pr} {j} {left} := Census.P05C3Byte.region (st:={fn}) (by decide +kernel)');parts.append((j,left,th))
        ext,part=combine(parts,'R',pr,'Census.P05C3Byte.join');spans.append(part)
        mod=put(PREFIX+'R'+str(i),[bank],ls+ext);mods.append(mod);groups['arithmetic'].append(mod)
    rupRoot,rupth=collect(mods,spans,'R',pr,'Census.P05C3Byte.join')
    final=put(PREFIX,[geomRoot,keyRoot,rupRoot],['open TrivialMask TrivialChain.p0_5',
        'theorem upper : count p0_5 (mask [3]) ≤ 3096 := by',
        f'  have h : Scope keys {n} (word {goal}) := complete (first:={first}) (stop:={size})',
        f'    (fun j hj => init_sound ({geomth} j (by omega) hj)) {rupth} (by decide) {goal} (by decide)',
        f'  exact conclude rowEq (fun j hj => {keyth} j (by omega) hj) h (by decide +kernel)',
        '#print axioms upper'])
    groups.update({'terminal':[final],'setup':[base],'word':[bank]})
    manifest={'deps':dep,'groups':groups,'packet':hashlib.sha256(packet.read_bytes()).hexdigest()}
    temp=out/('c3manifest.'+str(os.getpid()));temp.write_text(json.dumps(manifest));temp.replace(out/'c3manifest.json')
    print('emitted',size,'records,',len(groups['arithmetic']),'arithmetic and',len(groups['geometry']),'source/key pages',flush=True)
def run(out,phase,start,stop,deps,fastlib):
    data=json.loads((out/'c3manifest.json').read_text());parents=data['deps'];seen={};env=lean_env()
    pre=[*([fastlib] if fastlib else []),out,*deps,*[HERE/k for k in ('.p05-c3-rup','.p05-chart2/full-left','.p05-chart2/full-right','.p14-fiber-complement','.direct-upper-leaves')]]
    env['LEAN_PATH']=os.pathsep.join(str(d.resolve()) for d in pre)+os.pathsep+env['LEAN_PATH']
    lean=str(HERE.parent/'lean-4.24.0-linux/bin/lean')
    def build(m):
        if m not in parents:return m
        if m in seen:return seen[m]
        src=out/(m+'.lean');sig=hashlib.sha256(src.read_bytes()+b'\0'+' '.join(build(p) for p in parents[m]).encode()).hexdigest()
        memo=out/(m+'.ok');dest=out/(m+'.olean')
        with (out/(m+'.lock')).open('a') as lock:
            fcntl.flock(lock,fcntl.LOCK_EX)
            if not (dest.is_file() and memo.is_file() and memo.read_text()==sig):
                t=time.monotonic();tmp=out/(m+'.tmp.olean')
                subprocess.run([lean,'-j1','-M630','-s49152','--root=.','-o',tmp.name,src.name],cwd=out,env=env,check=True)
                tmp.replace(dest);memo.write_text(sig)
                print('checked',m,round(time.monotonic()-t,2),flush=True)
        seen[m]=sig;return sig
    items=data['groups'][phase]
    for m in items[start:stop]:build(m)
def main():
    a=argparse.ArgumentParser();a.add_argument('packet',type=Path);a.add_argument('--out',type=Path,default=Path('/tmp/p05-c3-terminal'))
    a.add_argument('--generate',action='store_true');a.add_argument('--fast-from',type=int,help='use the kernel-equivalent P05FastPaths source interpreter at or beyond this original clause ID');a.add_argument('--phase',choices=['setup','word','geometry','arithmetic','terminal'])
    a.add_argument('--fast-library',type=Path,help='preferred canonical P05FastPaths and P05FastGeometry module directory')
    a.add_argument('--start',type=int,default=0);a.add_argument('--stop',type=int);a.add_argument('--dependency',type=Path,action='append',default=[])
    p=a.parse_args();out=p.out.resolve()
    if p.generate:generate(p.packet,out,p.fast_from)
    if p.phase:run(out,p.phase,p.start,p.stop,p.dependency,p.fast_library)
if __name__=='__main__':main()
