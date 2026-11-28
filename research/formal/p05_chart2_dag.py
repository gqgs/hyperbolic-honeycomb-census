"""Repack exact row/polygon proof candidates into small arithmetic DAGs.
The numeric row masks and geometric witnesses are untrusted data. Lean
checks every referenced predecessor, original polygon, original row and
complete-cover bound.  The compact stream never depends on accepted masks.
"""
import argparse
from collections import Counter
from hashlib import sha256
import lzma
import os
from pathlib import Path
import re
import subprocess
from time import monotonic
from p05_chart2_zeros import HERE,WORK,lean_env
from three_cap_positive import table_data
from p05_upper_sample import geometry

EXTRA=(9,12,211,222,243,256)
WIDTH=18
KEY_WIDTH=536
HEADER=re.compile(r"^theorem n(\d+) : count problem (\d+) (?:=|≤) (\d+) :=$")
REF=re.compile(r"\bn(\d+)\b|Census\.P05Relabel\.completions_(\d+)|Census\.P05UpperRows\.Chart9\.completions")
WIT=re.compile(r"⟨(\d+),\[([0-9,]*)\],(\d+)⟩")

def pack(xs,w):
    if any(i<0 or i>=1<<w for i in xs):raise ValueError("packet field overflow")
    return sum(i<<(w*j) for j,i in enumerate(xs))

def texts(path):
    op=lzma.open if path.suffix==".xz" else open
    with op(path,"rt") as f:
        head=None;body=[]
        for line in f:
            match=HEADER.match(line.rstrip("\n"))
            if match or line.startswith("end "):
                if head:yield head,"".join(body).strip()
                head=match;body=[]
            elif head:body.append(line)
        if head:yield head,"".join(body).strip()

def originals(paths,limit=None):
    keys=[(1<<i,0) for i in EXTRA];rules=[i<<3 for i in EXTRA];stats=Counter()
    count=0;data=geometry();period=data[1];rowList=data[2];arcs=data[3];index=data[4]
    for path in paths:
        for head,term in texts(path):
            i,seed,n=map(int,head.groups())
            if i!=count:raise ValueError(("noncontiguous input",i,count))
            if limit is not None and len(keys)>=limit:return keys,rules,stats
            count+=1
            refs=[int(a)+len(EXTRA) if a else EXTRA.index(int(b) if b else 9) for a,b in REF.findall(term)]
            if any(k>=len(keys) for k in refs):raise ValueError("forward reference")
            def sub(k,s):
                if keys[k][0]&~s:raise ValueError(("unentailed antecedent",i,k))
                return keys[k][1]
            typ=term.lstrip("(").split()[0]
            if "close_eq " in term or typ=="missing_zero":
                m=WIT.search(term)
                x=int(m[1]);steps=list(map(int,m[2].split(","))) if m[2] else [];tail=int(m[3]);z=x
                w=x+(tail<<9)+(len(steps)<<18)+(pack(steps,10)<<21)
                if len(steps)!=period[x]-1:raise ValueError("wrong prefix length")
                for j in steps:
                    if not seed>>j&1:raise ValueError("missing prefix chart")
                    z=arcs[j][z]
                if z!=tail:raise ValueError("wrong polygon end")
                nextChart=index.get((tail,x))
                if typ=="missing_zero":
                    if nextChart is not None or refs:raise ValueError("polygon actually closes")
                    op=2;arg=w
                else:
                    j=int(re.search(r"close_eq \d+ (\d+) ",term)[1])
                    if nextChart!=j or len(refs)!=1 or sub(refs[0],seed|1<<j)>n:raise ValueError("bad forced chart")
                    op=3;arg=j+(refs[0]<<10)+(w<<(10+WIDTH))
            elif typ=="P05Chart2.absent_zero":
                j=int(re.search(r"\(i:=(\d+)\)",term)[1])
                if not seed>>j&1 or refs:raise ValueError("invalid excluded singleton seed")
                op=0;arg=j
            elif typ=="clash_zero":
                m=re.search(r"clash_zero \d+ (\d+) (\d+) (\d+) ",term);a,b,x=map(int,m.groups())
                if a==b or not (seed>>a&1 and seed>>b&1 and x in arcs[a] and x in arcs[b]):raise ValueError("invalid domain clash")
                op=1;arg=a+(b<<10)+(x<<20)
            elif typ=="zero_weaken":
                if len(refs)!=1 or sub(refs[0],seed)>n:raise ValueError("invalid weakening")
                op=4;arg=refs[0]
            elif typ in ("row_eq","TrivialRectangle.splitUpper"):
                pat=r"row_eq \d+ (\d+) " if typ=="row_eq" else r"\(j:=(\d+)\)"
                j=int(re.search(pat,term)[1]);row=rowList[j]
                if len(row)!=len(refs) or sum(sub(k,seed|1<<x) for k,x in zip(refs,row))>n:
                    raise ValueError("unjustified row upper")
                op=5;arg=j+(len(refs)<<5)+(pack(refs,WIDTH)<<11)
            elif typ=="TrivialRectangle.fullUpper":
                if n<1 or refs or not all(sum((seed>>x)&1 for x in row)==1 for row in rowList):
                    raise ValueError("incomplete terminal")
                op=6;arg=0
            else:raise ValueError(("unknown operation",typ))
            if n>255 or seed.bit_length()>528:raise ValueError("key outside encoding")
            stats[op]+=1
            keys.append((seed,n));rules.append(op+(arg<<3))
    return keys,rules,stats

def tree(branches,var):
    if len(branches)==1:return branches[0][1]
    k=len(branches)//2
    return f"(if {var}<{branches[k][0]} then {tree(branches[:k],var)} else {tree(branches[k:],var)})"

def packed_function(name,vals,wmax,chunk,decoder):
    branches=[] 
    for j in range(0,len(vals),chunk):
        a=vals[j:j+chunk];w=wmax or max(1,max(a).bit_length())
        branches.append((j//chunk,f"({w},{hex(pack(a,w))})"))
    return [f"private def {name}Pages (j : Nat) : Nat × Nat := {tree(branches,'j')}",
            f"def {name} (i : Nat) : Nat := let p := {name}Pages (i/{chunk}); {decoder}field p.1 p.2 (i%{chunk})"]

def emit(directory,prefix,keys,proofs,batch=16,pagesize=256,keysize=2048,fast=False,arith=False,goals=None,fuse=False,segments=(),indexed_from=None):
    directory.mkdir(exist_ok=True,parents=True);mods=[];ns="Census.P05Chart2.DAG."+prefix
    def put(name,deps,lines):
        s="\n".join([*("import "+i for i in deps),"namespace "+ns,"open Census.P05Chart2.DAG",
          "set_option maxHeartbeats 0","set_option maxRecDepth 120000","set_option Elab.async false",
          *lines,"end "+ns,""])
        file=directory/(name+".lean")
        if not file.exists() or file.read_text()!=s:file.write_text(s)
        mods.append(name);return name
    decoder='Fast.' if fast else ''
    base='P05Chart2DAGArith' if arith else ('P05Chart2DAGFast' if fast else 'P05Chart2DAG')
    itv='Fast.interval' if arith else 'interval_of_batch'
    keymods=[];blocks=[]
    for j in range(0,len(keys),keysize):
        k=j//keysize;name=f"k{k:04}"
        values=[(m<<8)+v for m,v in keys[j:j+keysize]]
        keymods.append(put(prefix+"K"+str(k),[base],packed_function(name,values,KEY_WIDTH,16,decoder)))
        blocks.append((k,f"{name} (j%{keysize})"))
    bank=put(prefix+"Keys",keymods,[f"def key (j : Nat) : Key := {decoder}getKey ({tree(blocks,'(j/'+str(keysize)+')')})"])
    pageMods=[];spans=[]
    def join(lines,fs):
        while len(fs)>1:
            nx=[]
            for k in range(0,len(fs),2):
                if k+1==len(fs):nx.append(fs[k]);continue
                a,b,s=fs[k];c,d,t=fs[k+1]
                if a+b!=c:raise ValueError("noncontiguous proof spans")
                z=f"ok{a}_{b+d}";lines.append(f"theorem {z} : Interval key {a} {b+d} := join {s} {t}")
                nx.append((a,b+d,z))
            fs=nx
        return fs[0]
    # Segments split only future pages. An unchanged prefix retains byte-for-byte
    # identical module names, proofs and restart-journal entries.
    pages=[]
    for j in range(0,len(proofs),pagesize):
        p=j//pagesize;size=pagesize
        for begin,limit in segments:
            if p>=begin:size=limit
        end=min(len(proofs),j+pagesize)
        for first in range(j,end,size):
            tag=f"{p:04}" if size==pagesize else f"{p:04}S{(first-j)//size:02}"
            pages.append((first,min(end,first+size),tag, batch if size==pagesize else min(batch,8)))
    indexed=False
    for first,end,tag,local_batch in pages:
        if not indexed and indexed_from is not None and first//pagesize>=indexed_from:
            from p05_chart2_lane import emit as emit_lookup
            mods.extend(emit_lookup(directory,tree))
            indexed=True
        page_interval="Lane.interval Lane.Data.good" if indexed else itv
        vals=proofs[first:end];name="d"+tag
        data=packed_function(name,vals,0,8,decoder)
        code=bank if fuse else put(prefix+"R"+tag,[bank],data)
        lines=data if fuse else []
        ls=[]
        for offset in range(0,len(vals),local_batch):
            a=first+offset;n=min(local_batch,len(vals)-offset);z=f"ok{a}_{n}"
            lines.append(f"theorem {z} : Interval key {a} {n} := {page_interval} " +
                         f"(rule:=fun k => {decoder}getRule {WIDTH} ({name} ({offset}+k))) (by decide +kernel)")
            ls.append((a,n,z))
        span=join(lines,ls);spans.append(span)
        pageMods.append(put(prefix+"P"+tag,[code]+(["P05Chart2LaneCert"] if indexed else []),lines))
    lines=[];s,n,top=join(lines,spans)
    last=len(keys)-1;m,v=keys[last]
    lines+=[f"theorem conclusion : Census.TrivialMask.count Census.p0_5 {m} ≤ {v} := finishRoot (last:={last}) {top} (by decide +kernel) (by decide +kernel)","#print axioms conclusion"]
    for name,k in (goals or {}).items():
        if not re.fullmatch(r"[a-z][A-Za-z0-9]*",name) or not 0<=k<len(keys):raise ValueError("invalid named conclusion")
        m,v=keys[k]
        lines.append(f"theorem {name} : Census.TrivialMask.count Census.p0_5 {m} ≤ {v} := Fast.finishAt (k:={k}) {top} (by decide) (by decide +kernel) (by decide +kernel)")
        lines.append("#print axioms "+name)
    put(prefix,pageMods,lines)
    return mods

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("output",type=Path);ap.add_argument("name")
    ap.add_argument("sources",nargs="+",type=Path)
    ap.add_argument("--first",type=int);ap.add_argument("--batch",type=int,default=16);ap.add_argument("--page",type=int,default=128)
    ap.add_argument("--build",action="store_true");ap.add_argument("--resume",action="store_true")
    ap.add_argument("--fast",action="store_true",help="extract packed digits by arithmetic division")
    ap.add_argument("--dependency",type=Path,action="append",default=[],help="additional upstream olean directory")
    ap.add_argument("--arith",action="store_true",help="use verified arithmetic for all polygon steps and closing lookups")
    ap.add_argument("--goals",type=Path,help="JSON object of additional named record indices")
    ap.add_argument("--fuse",action="store_true",help="include rule data in the proof page to reduce persistent artifacts")
    ap.add_argument("--segment",action="append",default=[],metavar="PAGE:SIZE",
                    help="subdivide pages from this page onward without invalidating earlier kernel work")
    ap.add_argument("--indexed-from",type=int,help="use the certified binary-search option table from this logical page")
    a=ap.parse_args()
    if not re.fullmatch(r"[A-Za-z][A-Za-z0-9]*",a.name):ap.error("invalid Lean module name")
    if len(a.sources)==1 and a.sources[0].name.endswith(".gdg.xz"):
        from p05_chart2_pack import read
        keys,rules=read(a.sources[0],a.first)
        st=Counter(z%8 for z in rules)
    else:keys,rules,st=originals(a.sources,a.first)
    w=a.output.resolve()
    if min(a.batch,a.page)<=0 or not keys:ap.error("positive page, batch and record counts required")
    import json
    goals=json.loads(a.goals.read_text()) if a.goals else {}
    if goals and not a.arith:ap.error("multiple conclusions require --arith")
    if a.indexed_from is not None and (not a.arith or a.indexed_from<0):ap.error("indexed lookup requires arithmetic mode and a nonnegative start")
    segments=[]
    for pair in a.segment:
        if not re.fullmatch(r"[0-9]+:[0-9]+",pair):ap.error("segment needs PAGE:SIZE")
        start,size=map(int,pair.split(":"))
        if not 0<size<=a.page or (segments and segments[-1][0]>=start):ap.error("invalid or unsorted segment")
        segments.append((start,size))
    mods=emit(w,a.name,keys,rules,a.batch,a.page,fast=a.fast or a.arith,arith=a.arith,goals=goals,fuse=a.fuse,segments=segments,indexed_from=a.indexed_from)
    print("keys",len(keys),"rules",dict(st),"last",keys[-1],"modules",len(mods),"source bytes",sum((w/(m+'.lean')).stat().st_size for m in mods),flush=True)
    if not a.build:return
    env=lean_env();env["LEAN_PATH"]=str(w)+os.pathsep+env["LEAN_PATH"]
    lean=HERE.parent/"lean-4.24.0-linux/bin/lean"
    if "version 4.24.0," not in subprocess.check_output([str(lean),"--version"],text=True):
        raise ValueError("the release requires pinned Lean 4.24.0")
    upstream=[w,*[p.resolve() for p in a.dependency],WORK/"release",HERE/".branch-intersections/olean",HERE/".trivial-positive/p0"]
    env["LEAN_PATH"]=os.pathsep.join(map(str,upstream))+os.pathsep+env["LEAN_PATH"]
    required=["P05Chart2Cut","P05Chart2DAG"]+(["P05Chart2DAGFast"] if a.fast or a.arith else [])+(["P05Chart2DAGArith"] if a.arith else [])
    # Only resume files that this exact source/dependency sequence produced.
    # Build directories must not be shared by concurrent invocations.
    journal=w/("."+a.name+".replay.json")
    old=json.loads(journal.read_text()) if a.resume and journal.exists() else {}
    checked={}
    version=subprocess.check_output([str(lean),"--version"],text=True)
    state=sha256((version+env["LEAN_PATH"]).encode())
    import resource
    for m in required+mods:
        src=HERE if m in required else w
        target=w/(m+".olean")
        state.update((src/(m+".lean")).read_bytes())
        source=state.hexdigest()
        if a.resume and target.is_file() and m in old and old[m][0]==source:
            if old[m][1]==sha256(target.read_bytes()).hexdigest():
                checked[m]=old[m]
                continue
        start=monotonic()
        cmd=[str(lean),"-j1","-M700","-s49152","--root=.","-o",str(target),m+".lean"]
        peak_anon=0
        with subprocess.Popen(cmd,cwd=src,env=env) as proc:
            while proc.poll() is None:
                try:
                    status=Path(f"/proc/{proc.pid}/status").read_text()
                    sample=re.search(r"^RssAnon:\s*(\d+)",status,re.M)
                    if sample:peak_anon=max(peak_anon,int(sample[1])//1024)
                except FileNotFoundError:pass
                if peak_anon>900:
                    proc.terminate();raise MemoryError("one Lean worker exceeded 900 MiB anonymous resident memory")
                try:proc.wait(timeout=.5)
                except subprocess.TimeoutExpired:pass
            if proc.returncode:raise subprocess.CalledProcessError(proc.returncode,cmd)
        checked[m]=(source,sha256(target.read_bytes()).hexdigest())
        tmp=journal.with_suffix(".tmp");tmp.write_text(json.dumps(checked,sort_keys=True));tmp.replace(journal)
        mb=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss//1024
        print("checked",m,"seconds",round(monotonic()-start,1),"peak_child_MiB",mb,"anon_MiB",peak_anon,flush=True)
if __name__=="__main__":main()
