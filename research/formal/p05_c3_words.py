"""Emit bounded kernel arithmetic for a cofactored p0_5 proof packet.

One immutable table supplies the actual clause bit words. Input witnesses
are checked once; learned rows thereafter contain only prior clause indices
and a proposed forced literal. The 11-bit literal field covers all 528 charts.
"""
import argparse,json,lzma,os,subprocess,time,tempfile
from pathlib import Path
from p05_chart2_dag import packed_function,tree,pack
from p05_chart2_minimize import bits
from p05_chart2_zeros import HERE,lean_env
from three_cap_positive import table_data

def listcode(vals):
    if len(vals)>=64:raise ValueError('clause length overflow')
    return len(vals)+64*pack(vals,11)

def emit(out,prefix,doc):
    out.mkdir(exist_ok=True,parents=True);mods=[]
    ns='Census.P05C3Rup.Word.'+prefix
    def put(suf,deps,ls):
        mod=prefix+suf;dst=out/(mod+'.lean')
        text='\n'.join([*('import '+k for k in deps),'namespace '+ns,
            'open Census.P05Chart2.DAG Census.TrivialMask Census.TrivialChain.p0_5 Census.BitRup',
            'set_option maxRecDepth 60000','set_option maxHeartbeats 0','set_option Elab.async false',*ls,'end '+ns,''])
        if not dst.exists() or dst.read_text()!=text:dst.write_text(text)
        mods.append(mod);return mod
    def table(label,vals,chunk=8,stride=2048):
        small=[];calls=[]
        for j in range(0,len(vals),stride):
            name=label+'p'+str(j//stride)
            small.append(put(name.capitalize(),['P05C3Words'],packed_function(name,vals[j:j+stride],0,chunk,'Fast.')))
            calls.append((j//stride,name+' (i%'+str(stride)+')'))
        rhs=tree(calls,'(i/'+str(stride)+')') if calls else '0'
        return put(label.capitalize(),small or ['P05C3Words'],[f'def {label} (i : Nat) : Nat := {rhs}'])
    rows=doc['rows'];first=next(i for i,(h,c) in enumerate(rows) if h[0]=='rup');stop=len(rows)
    blockers=sorted({h[1] for h,c in rows if h[0]=='forbidden'});lookup={m:j for j,m in enumerate(blockers)}
    if blockers and len(doc['goals'])!=1:raise ValueError('positive packets need an independent key population per counting conclusion')
    n=len(blockers)
    def hint(h):
        if h[0]=='bank':return 3+h[1]+8*h[2]
        if h[0]=='forbidden':return 5+8*lookup[h[1]]
        if h[0]=='row':return 8*h[1]
        if h[0]=='clash':return 1
        if h[0]=='path':return 2+8*h[1]
        raise ValueError(h)
    word=table('word',[sum(1<<x for x in set(c)) for h,c in rows])
    raw=table('encoded',[listcode(c) for h,c in rows[:first]])
    hs=table('hint',[hint(h) for h,c in rows[:first]],32)
    ks=table('keyCode',[listcode(list(bits(m))) for m in blockers])
    rowMasks=[sum(1<<i for i in r) for r in table_data('p0_5')[-2]]
    setup=put('Setup',[word,raw,hs,ks],['def raw (i : Nat) := unpack (encoded i)',
        'def keys (i : Nat) := unpack (keyCode i)','def rowMasks : List Nat := ['+','.join(map(hex,rowMasks))+']',
        'theorem rowEq : rowMasks=problem.rows.map mask := by decide +kernel',
        f'def good (j : Nat) := init word raw keys {n} hint j',
        f'theorem hits : ∀ j<{n}, DirectTreeUpper.hits rowMasks (mask (keys j))=true := fun j h =>',
        f'  span (test:=fun k => DirectTreeUpper.hits rowMasks (mask (keys k))) (s:=0) (n:={n}) (by decide +kernel) j (by omega) h'])
    def combine(z,parts,isR):
        lines=[]
        while len(parts)>1:
            more=[]
            for i in range(0,len(parts),2):
                a,ct,k=parts[i]
                if i+1==len(parts):more.append((a,ct,k));continue
                b,m,l=parts[i+1];assert b==a+ct
                name=f'{z}{a}n{ct+m}';pred='CheckRegion word' if isR else 'Span (fun i => good i=true)'
                kw='joinRegion' if isR else 'join'
                lines.append(f'theorem {name} : {pred} {a} {ct+m} := {kw} {k} {l}');more.append((a,ct+m,name))
            parts=more
        return lines,parts[0]
    def jblock(entries,isa):
        tag='R' if isa else 'G';parts=[];deps=[]
        for a,b,decls,steps in entries:
            ls,pr=combine(tag,steps,isa);parts.append(pr)
            deps.append(put(tag+str(a),[setup] if not isa else [word],decls+ls))
        ls,pr=combine(tag,parts,isa);mod=put(tag+'All',deps,ls)
        return mod,pr[2]
    inputs=[]
    for i in range(0,first,192):
        end=min(i+192,first);parts=[];defs=[]
        for j in range(i,end,8):
            m=min(8,end-j);k=f'G{j}n{m}'
            defs.append(f'theorem {k} : Span (fun i => good i=true) {j} {m} := span (by decide +kernel)')
            parts.append((j,m,k))
        inputs.append((i,end,defs,parts))
    ing,igot=jblock(inputs,False);bsize=128;learn=[]
    for i in range(first,stop,bsize):
        end=min(i+bsize,stop);shape=[];words=[];width=(stop-1).bit_length()+11
        for h,c in rows[i:end]:
            pairs=[(j<<11)+x for j,x in h[1]];s=len(pairs)
            if s>=1024:raise ValueError('long hint list')
            shape.append(s+1024*h[2]);words.append(pack(pairs,width))
        d='d'+str(i);z='z'+str(i)
        defs=packed_function(d,words,0,2,'Fast.')+packed_function(z,shape,0,8,'Fast.')
        fn='s'+str(i);defs.append(f'def {fn} (j : Nat) : Step := let k:=j-{i}; let sh:={z} k; ⟨digits {1<<width} (sh%1024) ({d} k), sh/1024⟩')
        parts=[]
        for j in range(i,end,8):
            m=min(8,end-j);k=f'R{j}n{m}'
            defs.append(f'theorem {k} : CheckRegion word {j} {m} := region (st:={fn}) (by decide +kernel)')
            parts.append((j,m,k))
        learn.append((i,end,defs,parts))
    rg,rgot=jblock(learn,True)
    lines=[f'private theorem actual (j : Nat) (h : j<{stop}) : Scope keys {n} (word j) :=',
        f'  complete (first:={first}) (stop:={stop}) (fun k h => init_sound ({igot} k (by omega) h)) {rgot} (by decide) j h']
    for j,s in doc['goals']:
        name=('bound' if n else 'zero')+'x'.join(map(str,s));ts='['+','.join(map(str,s))+']'
        if n: lines.extend([f'theorem {name} : count p0_5 (mask {ts})≤{n} :=',
            f'  conclude rowEq hits (actual {j} (by decide)) (by decide +kernel)'])
        else:lines.extend([f'theorem {name} : count p0_5 (mask {ts})=0 := Nat.eq_zero_of_le_zero',
            f'  (conclude rowEq hits (actual {j} (by decide)) (by decide +kernel))'])
        lines.append('#print axioms '+name)
    put('',[ing,rg],lines)
    return mods
def build(out,mods,logprefix='',deps=()):
    env=lean_env()
    linked=[out,*deps,*[HERE/k for k in ('.p05-c3-rup','.p05-chart2/full-left','.p05-chart2/full-right','.p14-fiber-complement','.direct-upper-leaves')]]
    env['LEAN_PATH']=os.pathsep.join(str(x.resolve()) for x in linked)+os.pathsep+env['LEAN_PATH']
    for m in mods:
        src=out/(m+'.lean');dst=out/(m+'.olean')
        if dst.exists() and dst.stat().st_mtime>src.stat().st_mtime:continue
        t=time.monotonic();subprocess.run([str(HERE.parent/'lean-4.24.0-linux/bin/lean'),'-j1','-M600','-s49152','--root=.','-o',dst.name,src.name],cwd=out,env=env,check=True)
        print(logprefix,'checked',m,round(time.monotonic()-t,2),flush=True)
def main():
    p=argparse.ArgumentParser();p.add_argument('packet',type=Path);p.add_argument('out',type=Path);p.add_argument('name')
    p.add_argument('--build',action='store_true');p.add_argument('--dependency',type=Path,action='append',default=[]);a=p.parse_args()
    with lzma.open(a.packet,'rt') as f:doc=json.load(f)
    out=a.out.resolve();mods=emit(out,a.name,doc)
    if a.build:build(out,mods,deps=a.dependency)
if __name__=='__main__':main()
