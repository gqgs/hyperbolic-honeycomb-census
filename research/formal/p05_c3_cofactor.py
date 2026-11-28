"""Cofactor the original chart constraints twice, solve only the residue, and
lift every shortened clause and every implication back to genuine original
RUP antecedents. The output never treats a cofactored row as an axiom."""
from pathlib import Path
import argparse,lzma,subprocess,sys,tempfile
from functools import lru_cache
from itertools import chain
from p05_c3_cadical import arena,literals
from bit_rup_slice import backward

def solve(residual,solver,tmp,rounds):
    vals=[(j,cl) for j,cl in enumerate(residual)];best=None
    for _ in range(rounds):
        path=tmp/'r.cnf';proof=tmp/'r.lrat'
        with path.open('w') as f:
            print('p cnf',528,len(vals),file=f)
            for _,c in vals:print(*c,0,file=f)
        code=subprocess.run([solver,'--lrat','--no-binary','-q',path,proof],stdout=subprocess.DEVNULL).returncode
        if code!=20:raise ValueError(('nonempty solver residual',code))
        with proof.open('rb') as f:
            f.seek(max(0,proof.stat().st_size-32768));last=int(f.read().splitlines()[-1].split(maxsplit=1)[0])
        n=len(vals);used,steps,_=backward(proof,last,n)
        db={j:vals[j-1][1] for j in used};deriv={}
        for j in sorted(steps):
            target,ants=steps[j];dead={x:None for x in target};why={};fin=None
            for h in ants:
                xs=[x for x in db[h] if x not in dead]
                if not xs:fin=h;break
                if len(xs)>1:
                    if any(-x in dead for x in xs):continue
                    raise ValueError(('not unit',j,h))
                x=xs[0]
                if -x not in dead:
                    dead[-x]=h;why[h]=(x,[(v,dead[v]) for v in db[h] if v!=x])
            if fin is None:raise ValueError('no conflict')
            inp=set();need=set();q=[(x,dead[x]) for x in db[fin]]
            while q:
                x,h=q.pop()
                if h is None:inp.add(x)
                elif h not in need:need.add(h);q+=why[h][1]
            db[j]=[v for v in target if v in inp]
            deriv[j]=(db[j],[(k,x) for k,(x,_) in why.items() if k in need],fin)
            if not db[j]:last=j;break
        todo=[last];live=set()
        while todo:
            j=todo.pop()
            if j in live:continue
            live.add(j)
            if j>n:
                c,steps,fin=deriv[j];todo+=list(k for k,x in steps)+[fin]
        base=sorted(k for k in live if k<=n);tops=sorted(k for k in live if k>n)
        score=len(base)+len(tops)+sum(len(deriv[k][1]) for k in tops)//4
        if best is None or score<best[0]:
            best=(score,{j:vals[j-1][0] for j in base},{j:deriv[j] for j in tops},last)
        if len(vals)==len(base):break
        vals=[vals[j-1] for j in base]
    return best[1:]

def build(data,seed,bl,solver,exe,bank,folder,temp,cap,rounds):
    req=[x+1 for x in seed];ban=[-x for x in req]
    s=temp/'seed';s.write_text(' '.join(map(str,seed)))
    bm=temp/'bans';bm.write_text(''.join(' '.join(str(i-1) for i in literals(m))+'\n' for m in bl))
    proto=temp/'phases';rawcnf=temp/'residual.cnf'
    subprocess.run([exe,folder/'p0_5.dead.cnf',bank,s,proto,bm,rawcnf,str(cap)],check=True,stderr=subprocess.DEVNULL)
    first={};second={};qt={};rt=[];g=None
    with proto.open() as f:
        for line in f:
            t=line[0];vals=list(map(int,line[2:].split()));j=vals[0]
            if t=='f':first[j]=vals[1]
            elif t=='u':second[j]=vals[1]
            elif t=='i':qt[j]=(vals[2:],vals[1])
            elif t=='r':
                assert j==len(rt);rt.append((vals[2:],vals[1]))
            elif t=='l':
                z=vals.index(0);qt[j]=(vals[1:z],list(zip(vals[z+1:-1:2],vals[z+2:-1:2])),vals[-1])
            elif t=='g':g=j
            else:raise ValueError(t)
    localbase=len(data)+len(bl);records=[];uses=set()
    def add(c,steps,fin):
        k=localbase+len(records);records.append((c,steps,fin));return k
    @lru_cache(None)
    def word(k):
        if k>=localbase:return records[k-localbase][0]
        if k>=len(data):return [-v for v in literals(bl[k-len(data)])]
        return list(map(int,data[k].split()[:-1]))
    def lift(source,want,fixed):
        c=list(dict.fromkeys(ban+want));target=set(c)
        if all(x in target for x in word(source)):return source
        units=[]
        for l in word(source):
            if l in target:continue
            r=fixed(-l)
            if r is not None:units.append((r,-l));target.add(l)
            else:raise ValueError(('reduction changed a nonfalse literal',seed,l,c,word(source)))
        return add(c,units,source)
    @lru_cache(None)
    def fixed1(k):
        if k in req:return None
        return lift(first[k],[k],fixed1)
    @lru_cache(None)
    def qref(j):
        row=qt[j]
        if len(row)==2:
            c,parent=row;return lift(parent,c,fixed1)
        c,steps,last=row
        return add(list(dict.fromkeys(ban+c)),[(qref(a),v) for a,v in steps],qref(last))
    @lru_cache(None)
    def fixed2(k):return lift(qref(second[k]),[k],fixed2)
    @lru_cache(None)
    def rref(j):
        c,parent=rt[j];return lift(qref(parent),c,fixed2)
    if g is not None:root=qref(g)
    else:
        init,learned,final=solve([a for a,k in rt],solver,temp,rounds)
        mp={j:rref(k) for j,k in init.items()}
        for j,(c,steps,fin) in sorted(learned.items()):
            mp[j]=add(list(dict.fromkeys(ban+c)),[(mp[h],v) for h,v in steps],mp[fin])
        root=mp[final]
    if word(root)!=ban:root=add(ban,[],root)
    live=set();stack=[root]
    while stack:
        j=stack.pop()
        if j in live:continue
        live.add(j)
        if j>=localbase:
            c,units,fin=records[j-localbase];stack+=list(k for k,x in units)+[fin]
    lines=[]
    for j in sorted(live):
        if j<len(data):lines.append('i '+str(j))
        elif j<localbase:lines.append(f'b {j} {bl[j-len(data)]}')
        else:
            c,units,fin=records[j-localbase]
            lines.append(' '.join(map(str,['l',j,*c,0,*(v for k,x in units for v in (k,x)),fin])))
    lines.append(' '.join(map(str,['g',root,*seed])))
    return '\n'.join(lines)+'\n',len(first),len(rt),len(second),g is not None
def main():
    p=argparse.ArgumentParser();p.add_argument('goals',type=Path);p.add_argument('out',type=Path)
    p.add_argument('--bank',type=Path,required=True);p.add_argument('--folder',type=Path,default=Path('.trivial-search'))
    p.add_argument('--solver',type=Path,default=Path('../lean-4.24.0-linux/bin/cadical'))
    p.add_argument('--exe',type=Path,default=Path('.p05-c3-rup/cofactor'));p.add_argument('--masks',type=Path)
    p.add_argument('--budget',type=int,default=250);p.add_argument('--rounds',type=int,default=3);a=p.parse_args()
    a.out.mkdir(exist_ok=True,parents=True)
    n,rows=arena(a.folder,a.bank);ms=list(map(int,a.masks.read_bytes().splitlines())) if a.masks else []
    sys.setrecursionlimit(15000)
    with tempfile.TemporaryDirectory() as t:
        for line in a.goals.read_text().splitlines():
            seed=list(map(int,line.split()));m=sum(1<<i for i in seed);bl=[x for x in ms if x&m==m]
            dest=a.out/('x'.join(map(str,seed))+'.trace.xz')
            if dest.exists():continue
            text,initial,remain,probed,solved=build(rows,seed,bl,a.solver,a.exe,a.bank,a.folder,Path(t),a.budget,a.rounds)
            tmp=dest.with_suffix('.new')
            with lzma.open(tmp,'wt',preset=1) as f:f.write(text)
            tmp.replace(dest)
            print(dest.stem,'bound',len(bl),'initial fixed',initial,'residual',remain,'secondary fixed',probed,'probed conflict',solved,'rows',text.count('\n'),'bytes',dest.stat().st_size,flush=True)
if __name__=='__main__':main()
