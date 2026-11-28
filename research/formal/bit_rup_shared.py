"""Stream the full p2_5 absolute-ID RUP certificate into persistent Lean pages."""
import argparse
from functools import lru_cache
from hashlib import sha256
import json
import lzma
import os
from pathlib import Path
import platform
import subprocess
import time

from bit_rup_absolute import BASE, P, pu, bits
from bit_rup_branch import build
from bit_rup_slice import sha
from trivial_search_check_upper import take, words

HERE = Path(__file__).resolve().parent
LEAN = HERE.parent/"lean-4.24.0-linux"/"bin"/"lean"
TOTAL = 804097
NS = "Census.P25SharedRup"
def prefix(p): return f"P{p:04}"
def mod(p, suffix): return "P25Shared"+prefix(p)+suffix

def pages(directory, stop, skip_before=0):
    digs=dict((n,h) for h,n in (line.split() for line in (HERE/"trivial_search_upper.sha256").read_text().splitlines()))
    def read(s):
        path=directory/f"p2_5.{s}.xz"
        if sha(path)!=digs[path.name]: raise ValueError(f"wrong digest for {path}")
        return path
    masks=[];seen=set()
    with lzma.open(read("inputs"),"rt") as f:
        for line in f:
            vals,tag,_=json.loads(line)
            if tag not in {"row","clash","path"}: raise ValueError("unexpected source")
            m=bits(2*(abs(k)-1)+int(k>0) for k in vals)
            if m not in seen: masks.append(m);seen.add(m)
    if len(masks)!=BASE: raise ValueError("wrong original dictionary")
    del seen
    stream=words(lzma.decompress(read("rup").read_bytes()),b"CRUP1")
    for lo in range(0,stop,P):
        raw=[];packed=[];references=0;used=set()
        for j in range(lo,min(lo+P,stop)):
            xs=[take(stream) for _ in range(take(stream))]
            length=take(stream)
            if j<skip_before:
                # Only the signed mask is needed for future absolute lookups.
                # Consume the prior record without replaying its proof.
                for _ in range(length): take(stream)
                masks.append(bits(xs))
                continue
            refs=[take(stream) for _ in range(length)]
            if not refs or max(refs)>=BASE+j or len(refs)>256:
                raise ValueError("invalid absolute earlier references")
            d=bits(xs);combined=d
            entry=0
            for e,ref in enumerate(refs[:-1]):
                r=masks[ref] & ~d
                if r<=0 or r&(r-1): raise ValueError("non-unit on initial target")
                x=r.bit_length()-1
                if x>=732: raise ValueError("literal outside the original table")
                entry|=(ref*1024+x)<<(32*e);combined|=1<<(x^1)
            if masks[refs[-1]] & ~combined: raise ValueError("no final conflict")
            packed.append(refs[-1]+((len(refs)-1+256*entry)<<20))
            raw.append(pu(xs));masks.append(d)
            used.update(x for x in refs if x<BASE);references+=len(refs)
        if raw: yield raw,packed,references,len(used)
    if stop==TOTAL and next(stream,None) is not None:
        raise ValueError("unexpected trailing records in the complete learned stream")

def tree(values, x, offset=0):
    if len(values)==1:return values[0]
    k=len(values)//2
    return f"(if {x} < {offset+k} then {tree(values[:k],x,offset)} else {tree(values[k:],x,offset+k)})"

def packfun(label, values, chunk=16):
    pairs=[]
    for k in range(0,len(values),chunk):
        sub=values[k:k+chunk]
        width=max(1,max(sub).bit_length())
        z=sum(v<<(j*width) for j,v in enumerate(sub))
        pairs.append(f"({width}, {hex(z)})")
    return [f"private def {label}Pages (j : Nat) : Nat × Nat := "+tree(pairs,"j"),
            f"def {label} (j : Nat) := let d:={label}Pages (j/{chunk}); (d.2 >>> (d.1*(j%{chunk}))) % (1 <<< d.1)"]

def forest(n):
    out=[];start=0
    while n:
        size=1<<(n.bit_length()-1)
        out.append((start+size-1,size.bit_length()-1));start+=size;n-=size
    return out

def emit(folder, p, raw, hints, batch, per, data_only=False, marked=False, steps_only=False):
    todo=[];lo=BASE+p*P;limit=lo+len(raw);ns=prefix(p)
    def put(suffix, imports, statements):
        m=mod(p,suffix);path=folder/(m+".lean")
        text="\n".join([*("import "+x for x in imports),"",f"namespace {NS}.{ns}",
                    "open Census.BitRup","set_option maxRecDepth 120000","set_option maxHeartbeats 0",
                    *statements,"end "+NS+"."+ns,""])
        if not path.is_file() or path.read_text()!=text:path.write_text(text)
        todo.append(m);return m
    def block(pg,k): return ("" if pg==p else prefix(pg)+".")+f"block{k}"
    imp=["BitRupShared"]
    if p: imp.append(mod(p-1,"Data"))
    lines=packfun("localCode",raw)
    lines.append(f"def block0 (j : Nat) := localCode (j-{lo})")
    k=1
    while (p+1)%(1<<k)==0:
        split=p+1-(1<<(k-1))
        lines.append(f"def block{k} (j : Nat) := if j<{BASE+P*split} then {block(split-1,k-1)} j else {block(p,k-1)} j")
        k+=1
    fs=forest(p+1)
    expr=block(*fs[-1])+" j"
    for pg,k2 in reversed(fs[:-1]):expr=f"if j<{BASE+(pg+1)*P} then {block(pg,k2)} j else "+expr
    lines.append("def code (j : Nat) := "+expr)
    earlier="fun _ => 0" if not p else prefix(p-1)+".code"
    lines+= [f"theorem earlier {{j : Nat}} (lo : base ≤ j) (hi : j < {lo}) : code j = ({earlier}) j := by"]
    if not p:lines.append("  unfold base at lo; omega")
    else:
        defs=["code",prefix(p-1)+".code"]+[f"block{t}" for t in range(k-1,0,-1)]
        boundaries = {BASE+(pg+1)*P for pg,_ in fs[:-1]+forest(p)[:-1]}
        boundaries.update(BASE+P*(p+1-(1<<(t-1))) for t in range(1,k))
        cuts=sorted(boundaries)
        assert cuts[-1]==lo
        for idx,b in enumerate(cuts):
            lines.append(f"  by_cases q{idx} : j < {b}")
            choices=[f"if_neg q{q}" for q in range(idx)]+[f"if_pos q{idx}"]
            choices += [f"if_pos (show j < {x} by omega)" for x in cuts[idx+1:]]
            lines.append("  · simp only ["+",".join(defs+choices)+"]")
        lines.append("  omega")
    data=mod(p,"Data") if steps_only else put("Data",imp,lines)
    if data_only: return todo
    hx=put("Hints",[data],[*packfun("trace",hints),
        f"def hints (i : Nat) := trace (i-{lo})",
        "def test := valid code hints"])
    intervals=[(i,min(batch,limit-i),f"ok{i}") for i in range(lo,limit,batch)]
    shards=[]
    for k in range(0,len(intervals),per):
        shards.append(put(f"Test{k//per:03}",[hx],[
            f"theorem {th} : Lanes.segment test {i} {n} = true := by decide +kernel" for i,n,th in intervals[k:k+per]]))
    sums=[]
    while len(intervals)>1:
        nexts=[]
        for k in range(0,len(intervals),2):
            i,n,aa=intervals[k]
            if k+1==len(intervals):nexts.append(intervals[k]);continue
            j,m,bb=intervals[k+1];assert i+n==j
            th=f"sum{i}_{n+m}"
            sums.append(f"theorem {th} : Lanes.segment test {i} {n+m}=true := Lanes.segment_join test {i} {n} {m} {aa} {bb}")
            nexts.append((i,n+m,th))
        intervals=nexts
    th=intervals[0][2]
    step=put("Step",shards,[*sums,
        f"theorem extend (a : Nat → Bool) (prior : ∀ i < {lo}, Sparse.Satisfies a (table ({earlier}) i)) :",
        f"    ∀ i < {limit}, Sparse.Satisfies a (table code i) :=",
        f"  transfer a code ({earlier}) hints {lo} {len(raw)} (fun _ h₁ h₂ => earlier h₁ h₂) prior {th}",
        "#print axioms extend"])
    if steps_only: return todo
    prior=prefix(p-1)+".consequence a initial" if p else "by intro i hi; have h : i < base := hi; simpa only [table,if_pos h] using initial i h"
    result=put("Result",[step]+([mod(p-1,"Result")] if p else []),[
        "theorem consequence (a : Nat → Bool)",
        "    (initial : ∀ i < base, Sparse.Satisfies a (Census.P25UpperChunks.original i)) :",
        f"    ∀ i < {limit}, Sparse.Satisfies a (table code i) :=",
        f"  extend a ({prior})",
        "#print axioms consequence"])
    if marked:
        put("Marked",[result,"P25UpperOriginal"],[
            "open Census.TrivialMask Census.TrivialChain.p2_5",
            "theorem selectors (ids : List Nat) (sol : ids ∈ fullSolutions problem) :",
            f"    ∀ i < {limit}, Sparse.Satisfies (mask ids).testBit (table code i) :=",
            "  consequence _ (Census.P25UpperChunks.original_valid ids sol)",
            "#print axioms selectors"])
    return todo

def imports(path):
    return tuple(line.split()[1] for line in path.read_text().splitlines() if line.startswith("import "))

def build_checked(name,src,out,prebuilt,lean,state,rss_mib=1120,runner=None):
    # Each cached compiler invocation is bound to the source, the Lean executable
    # and each imported object. Fresh replay does not read stamps from elsewhere.
    def find(dep):
        system_lib=lean.resolve().parent.parent/"lib"/"lean"
        for directory in [out,*prebuilt,system_lib]:
            f=directory/(dep.replace(".","/")+".olean")
            if f.is_file():return f
        raise FileNotFoundError(dep+".olean")
    def h(path):
        st=path.stat()
        return file_hash(str(path.resolve()),st.st_size,st.st_mtime_ns)
    entry={"source":h(src),"compiler":h(lean),"imports":{n:h(find(n)) for n in imports(src)}}
    artifact=out/(name+".olean");record=state/(name+".json")
    if artifact.is_file() and record.is_file():
        old=json.loads(record.read_text())
        if old==dict(entry,object=h(artifact)):return False
    (runner or build)(lean,src,out,rss_mib,prebuilt)
    tmp=record.with_suffix(".tmp")
    tmp.write_text(json.dumps(dict(entry,object=h(artifact)),sort_keys=True)+"\n");tmp.replace(record)
    return True

@lru_cache(maxsize=None)
def file_hash(path, size, mtime_ns): return sha(Path(path))

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("output",type=Path);p.add_argument("--directory",type=Path,required=True)
    p.add_argument("--count",type=int,default=4096)
    p.add_argument("--batch",type=int,default=16);p.add_argument("--per-file",type=int,default=8)
    p.add_argument("--stage",choices=("all","data"),default="all")
    p.add_argument("--marked",action="store_true",help="also instantiate the complete certified original-selector theorem")
    p.add_argument("--prebuilt",action="append",default=[],type=Path)
    p.add_argument("--lean",type=Path,default=LEAN);p.add_argument("--build",action="store_true")
    a=p.parse_args()
    if not (0<a.count<=TOTAL and (a.count%P==0 or a.count==TOTAL)):p.error("use immutable 1,024-row pages or the full table")
    if a.batch<=0 or a.per_file<=0:p.error("invalid reduction interval")
    folder=a.output;folder.mkdir(exist_ok=True,parents=True)
    out=folder/"olean";state=folder/"verified"
    if a.build:
        out.mkdir(exist_ok=True);state.mkdir(exist_ok=True)
        # Rebuild the transitive private source closure by default. Explicit
        # prebuilt directories can reuse a separately checked dependency bank.
        from p25_original import read_original,output_bank
        if not any((d/"P25UpperOriginalData.olean").is_file() for d in a.prebuilt):
            output_bank(folder,read_original(a.directory))
        visited=set()
        def ensure(module):
            if module in visited: return
            visited.add(module)
            if module not in {"BitRupAbsolute","BitRupShared"} and any((d/(module.replace(".","/")+".olean")).is_file() for d in a.prebuilt):
                return
            candidate=module.replace(".","/")+".lean"
            src=next((d/candidate for d in [folder,HERE] if (d/candidate).is_file()),None)
            if src is None: return  # The pinned toolchain supplies its own libraries.
            for dependency in imports(src): ensure(dependency)
            build_checked(module,src,out,a.prebuilt,a.lean,state)
        ensure("BitRupShared")
    for k,(raw,hints,refs,used) in enumerate(pages(a.directory,a.count)):
        layout=folder/(prefix(k)+".layout.json")
        batch,per=(json.loads(layout.read_text()) if layout.is_file() else (a.batch,a.per_file))
        if batch<1 or per<1: raise ValueError("invalid stored reduction layout")
        begin=time.monotonic();n=0
        while True:
            todo=emit(folder,k,raw,hints,batch,per,a.stage=="data",a.marked)
            manifest={"start":BASE+k*P,"stop":BASE+k*P+len(raw),"originals":used,"references":refs,
                "batch":batch,"per_file":per,"modules":{m:sha(folder/(m+".lean")) for m in todo}}
            key=prefix(k)+"."+a.stage+(".marked" if a.marked else "")+".manifest.json"
            (folder/key).write_text(json.dumps(manifest,sort_keys=True,indent=2)+"\n")
            if not a.build: break
            try:
                for m in todo:
                    n+=build_checked(m,folder/(m+".lean"),out,a.prebuilt,a.lean,state)
            except RuntimeError:
                if not m.startswith(mod(k,"Test")) or batch==per==1: raise
                # Restart only the affected immutable page. The mathematical interval
                # stays fixed and every new reduction still has to pass the kernel.
                if per>1: per=max(1,per//2)
                else: batch=max(1,batch//2)
                layout.write_text(json.dumps([batch,per])+"\n")
                print(f"Retrying page {k} with {batch} rows/check and {per} checks/module",flush=True)
                continue
            print(f"Verified {a.stage} page {k}: {manifest['stop']-BASE} cumulative, {refs} references, {n} new objects in {time.monotonic()-begin:.2f}s",flush=True)
            break

if __name__=="__main__":main()
