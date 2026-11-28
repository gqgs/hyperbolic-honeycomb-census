"""Extract a closed conditional RUP packet. Every retained initial clause carries original
geometry or a reference to an earlier kernel-checked zero count. No solution masks are used."""
import argparse,json,lzma
from pathlib import Path
from dead_options import dimacs
from dead_options_rup import code
from p05_chart2_dag import tree

def make(trace,bank,folder,choose):
    learned={};goals=[]
    for line in trace.read_text().splitlines():
        tag,*rest=line.split();d=list(map(int,rest))
        if tag=="l":
            j=d[0];z=d.index(0);learned[j]=(d[1:z],list(zip(d[z+1:-1:2],d[z+2:-1:2])),d[-1])
        elif tag=="g" and (not choose or tuple(d[1:]) in choose):
            goals.append((d[0],d[1:]))
    if not goals: raise ValueError("no selected certified goals")
    todo=[j for j,s in goals];live=set()
    while todo:
        j=todo.pop()
        if j in live:continue
        live.add(j)
        if j in learned:
            _,steps,last=learned[j]
            todo.extend(i for i,_ in steps);todo.append(last)
    bankRows=[list(map(int,line.split())) for line in bank.read_text().splitlines()] if bank else []
    inputs={}; cutoff=len(bankRows)
    for j in sorted(live):
        if j<cutoff:
            src,i,*a=bankRows[j]
            inputs[j]=(["bank",src,i],[-k-1 for k in a])
    ids={j-cutoff:j for j in live if j>=cutoff and j not in learned}
    if ids:
        target=len(live)-sum(i in learned for i in live)
        geom=dimacs(folder/"p0_5.dead.cnf");front=0
        with (folder/"p0_5.compact.facts").open() as facts:
            for line in facts:
                tag,h=json.loads(line)
                if tag=="block":continue
                c=next(geom)
                if front in ids:inputs[ids[front]]=([tag,h],list(c))
                front+=1
                if len(inputs)==target:break
    ordered=sorted(inputs)+sorted(live&learned.keys());ref={i:j for j,i in enumerate(ordered)}
    rows=[[tag,list(map(code,c))] for c_id in sorted(inputs) for tag,c in [inputs[c_id]]]
    for i in ordered[len(rows):]:
        c,units,last=learned[i]
        rows.append([['rup',[[ref[j],code(k)] for j,k in units],ref[last]],list(map(code,c))])
    return dict(rows=rows,goals=[[ref[j],a] for j,a in goals])

def write_pack(out,packet):
    with lzma.open(out,'wt',preset=3) as f:json.dump(packet,f,separators=(',',':'))

def emit(out,prefix,p):
    out.mkdir(exist_ok=True,parents=True)
    ns='Census.P05C3Rup.'+prefix
    mods=[]
    def put(m,imports,content):
        dst=out/(m+'.lean');text='\n'.join([*('import '+i for i in imports),'namespace '+ns,
            'open TrivialMask TrivialChain.p0_5 BitRup BitRup.Sparse','set_option maxRecDepth 40000',
            'set_option maxHeartbeats 0','set_option Elab.async false',*content,'end '+ns,''])
        if not dst.exists() or dst.read_text()!=text:dst.write_text(text)
        mods.append(m);return m
    def ls(a):return '['+','.join(map(str,a))+']'
    def fn(name,kind,arr):
        return 'def '+name+' (i : Nat) : '+kind+' := '+tree(arr,'i')
    r=p['rows']
    blockers=sorted({h[1] for h,c in r if h[0]=='forbidden'})
    lookup={m:j for j,m in enumerate(blockers)}
    pos=bool(blockers)
    if pos and len(p['goals'])!=1:raise ValueError('use one positive scope for a counted root')
    first=next(i for i,(h,c) in enumerate(r) if h[0]=='rup')
    data=[];db={key:[] for key in ['row','hint','step']}
    T={'row':'List Nat','hint':('Source' if pos else 'Input'),'step':'BitRup.Step'}
    def fill(k,a,b,vals):
        name=k+str(a);m=prefix+k.capitalize()+str(a)
        data.append(put(m,['P05C3Covered' if pos else 'P05C3Input'],[fn(name,T[k],[(j,x) for j,x in enumerate(vals,a)])]))
        db[k].append((a,name+' i'))
    for a in range(0,len(r),128):
        b=min(len(r),a+128);fill('row',a,b,[ls(c) for h,c in r[a:b]])
    def hint(d):
        tag=d[0]
        if tag=='bank':return ('.rightBank ' if d[1] else '.leftBank ')+str(d[2])
        if tag=='clash':return '.original .clash'
        return '.original (.'+('polygon' if tag=='path' else 'row')+' '+str(d[1])+')'
    if pos:
        originalHint=hint
        def hint(d):
            if d[0]=='forbidden':return '.outside '+str(lookup[d[1]])
            return '.known ('+originalHint(d)+')'
        from p05_upper_rows import actual_table
        from p05_chart2_minimize import bits
        from three_cap_positive import table_data
        rows=table_data('p0_5')[-2]
        checks=put(prefix+'Keys',['P05C3Covered'],[
            fn('keys','List Nat',[(j,ls(bits(m))) for j,m in enumerate(blockers)]),
            'def rowMasks : List Nat := '+ls([sum(1<<i for i in row) for row in rows]),
            'theorem rowEq : rowMasks=problem.rows.map mask := by decide +kernel',
            f'theorem hit : ∀ j<{len(blockers)}, DirectTreeUpper.hits rowMasks (mask (keys j))=true := fun j h =>',
            f'  span (test:=fun k => DirectTreeUpper.hits rowMasks (mask (keys k))) (s:=0) (n:={len(blockers)}) (by decide +kernel) j (by omega) h'])
        data.append(checks)
    for a in range(0,first,128):
        b=min(first,a+128);fill('hint',a,b,[hint(h) for h,c in r[a:b]])
    for a in range(first,len(r),64):
        b=min(len(r),a+64)
        fill('step',a,b,['⟨'+ls([j*2048+k for j,k in h[1]])+','+str(h[2])+'⟩' for h,c in r[a:b]])
    top=put(prefix+'Data',data,[fn(k,T[k],vals) for k,vals in db.items()])
    deps=[];spans=[]
    def merge(z,term,group):
        while len(group)>1:
            ng=[]
            for pos in range(0,len(group),2):
                x=group[pos]
                if pos+1==len(group):ng.append(x);continue
                i,n,h=x;j,m,t=group[pos+1];assert i+n==j
                name=f'{z}{i}n{n+m}'
                term.append(f'theorem {name} : Span {pred} {i} {n+m} := join {h} {t}');ng.append((i,n+m,name))
            group=ng
        return group[0]
    for flag,start,end,stride,pred in [('G',0,first,16,(f'(fun j => checkedSource row keys {len(blockers)} hint j=true)' if pos else '(fun j => inputOK row hint j=true)')),
        ('R',first,len(r),4,'(fun j => Sparse.pass row 2048 j (step j)=true)')]:
        chunks=[]
        for a in range(start,end,96 if flag=='G' else 12):
            b=min(a+(96 if flag=='G' else 12),end)
            terms=[];group=[]
            for j in range(a,b,stride):
                n=min(stride,b-j);name=f'{flag}{j}n{n}'
                terms.append(f'theorem {name} : Span {pred} {j} {n} := span (by decide +kernel)');group.append((j,n,name))
            chunks.append(merge(flag,terms,group));deps.append(put(prefix+flag+str(a),[top],terms))
        final=[]
        joined=merge(flag,final,chunks)
        dims=put(prefix+flag+'All',deps,final)
        spans.append((joined[2],dims));deps=[]
    final=[f'private theorem proved (i : Nat) (hi : i<{len(r)}) : Holds (row i) :=',
       f'  finish (base:=2048) (first:={first}) (stop:={len(r)}) (step:=step)',
       f'    (fun j h => input_holds ({spans[0][0]} j (by omega) h)) {spans[1][0]} (by decide) i hi']
    if pos:
        final=[f'private theorem proved (i : Nat) (hi : i<{len(r)}) : Covered keys {len(blockers)} (row i) :=',
            f'  finish_off (base:=2048) (first:={first}) (stop:={len(r)}) (step:=step)',
            f'    (fun j h => covered_input ({spans[0][0]} j (by omega) h)) {spans[1][0]} (by decide) i hi']
    for j,seed in p['goals']:
        if pos:
            name='upper'+'x'.join(map(str,seed))
            final.extend([f'theorem {name} : count p0_5 (mask {ls(seed)})≤{len(blockers)} :=',
                f'  bounded rowEq hit (show Covered keys {len(blockers)} (row {j}) from proved {j} (by decide))',
                '#print axioms '+name])
            continue
        name='zero'+'x'.join(map(str,seed))
        final.extend([f'theorem {name} : count p0_5 (mask {ls(seed)})=0 :=',
            f'  (zero_iff _).mpr (show Holds (row {j}) from proved {j} (by decide))',
            '#print axioms '+name])
    put(prefix,[x for _,x in spans],final)
    return mods

def main():
    a=argparse.ArgumentParser();sp=a.add_subparsers(dest='cmd',required=True)
    p=sp.add_parser('pack');p.add_argument('trace',type=Path);p.add_argument('out',type=Path)
    p.add_argument('--bank',type=Path);p.add_argument('--input',type=Path,default=Path('.trivial-search'))
    p.add_argument('--seed',action='append',default=[])
    e=sp.add_parser('emit');e.add_argument('packet',type=Path);e.add_argument('dir',type=Path);e.add_argument('prefix')
    e.add_argument('--build',action='store_true')
    arg=a.parse_args()
    if arg.cmd=='pack':
        packet=make(arg.trace,arg.bank,arg.input,{tuple(map(int,x.split(','))) for x in arg.seed})
        write_pack(arg.out,packet);print('deduplicated rows',len(packet['rows']),'goals',len(packet['goals']))
    else:
        with lzma.open(arg.packet,'rt') as f:p=json.load(f)
        mods=emit(arg.dir,arg.prefix,p)
        if arg.build:
            import os,subprocess,time
            from p05_chart2_zeros import lean_env,HERE
            path=arg.dir.resolve();env=lean_env()
            dirs=[path,*[HERE/s for s in ('.p05-c3-rup','.p05-chart2/full-left','.p05-chart2/full-right','.p05-chart3','.p14-fiber-complement','.direct-upper-leaves','.branch-intersections/olean','.trivial-positive/p0','.trivial-positive')]]
            env['LEAN_PATH']=os.pathsep.join(map(str,dirs))+os.pathsep+env['LEAN_PATH']
            for m in mods:
                if (path/(m+'.olean')).is_file() and (path/(m+'.olean')).stat().st_mtime>(path/(m+'.lean')).stat().st_mtime:continue
                t=time.monotonic()
                subprocess.run([str(HERE.parent/'lean-4.24.0-linux/bin/lean'),'-j1','-M630','-s49152','--root=.','-o',m+'.olean',m+'.lean'],cwd=path,env=env,check=True)
                print('checked',m,round(time.monotonic()-t,2),flush=True)
if __name__=='__main__':main()
