"""Emit the mixed fiber's ordered implication proof and signed dictionaries."""
import argparse
from hashlib import sha256
import json
import lzma
from pathlib import Path
import os
import re
import subprocess
import time

from archive_positive import write
from bit_rup_shared import packfun as packed_pages,tree
from p25_original_check import joined

HERE=Path(__file__).resolve().parent
PACKET="f33b36d6c5c95950328a16176299264bb8536c33a3cef606e60ed97d64bc6cef"
NAME="P05Mixed"; NS="Census.P05Mixed"
def mask(xs):return sum(1<<x for x in set(xs))

def load_packet():
    f=HERE/"p05_mixed_13840.xz"
    if sha256(f.read_bytes()).hexdigest()!=PACKET:raise ValueError("mixed packet digest mismatch")
    with lzma.open(f,"rt") as stream:
        header=json.loads(next(stream))
        return header,[json.loads(line) for line in stream]

def packfun(label,values,chunk=16):
    # Natural division by powers of two reduces directly in the pinned kernel.
    pages,lookup=packed_pages(label,values,chunk)
    lookup=(f"def {label} (j : Nat) := let d:={label}Pages (j/{chunk}); "
        f"(d.2 / 2^(d.1*(j%{chunk}))) % (2^d.1)")
    return [pages,lookup]

class Bundle:
    def __init__(self,out):
        self.out=out
        self.modules=[]
    def emit(self,suffix,imports,lines):
        m=NAME+suffix
        code="\n".join([*("import "+x for x in imports),"","namespace "+NS,
            "open BitRup BitRup.Lanes TrivialMask FiberComplement",
            "set_option maxHeartbeats 0","set_option maxRecDepth 180000",
            "set_option exponentiation.threshold 16384","set_option Elab.async false",
            *lines,"end "+NS,""])
        write(self.out/(m+".lean"),code)
        self.modules.append(m)
        return m
    def field(self,suffix,label,items,span,chunk,imports=("FiberComplement","BitRupAbsolute")):
        parts=[]
        for i in range(0,len(items),span):
            part=label+str(i//span)
            parts.append((self.emit(suffix+str(i//span),imports,packfun(part,items[i:i+span],chunk)),part))
        if not parts: return self.emit(suffix,imports,[f"def {label} (_ : Nat) := 0"])
        expr=tree([f"{part} (i%{span})" for _,part in parts],f"(i/{span})")
        return self.emit(suffix,[m for m,_ in parts],[f"def {label} (i : Nat) := {expr}"])
    def checks(self,label,test,first,size,group,per,dep):
        checks=[];batches=[]
        for k in range(first,first+size,group*per):
            spans=[];lines=[]
            for i in range(k,min(k+group*per,first+size),group):
                n=min(group,first+size-i);th=f"{label}_{i}"
                lines.append(f"private theorem {th} : segment {test} {i} {n} = true := by decide +kernel")
                spans.append((i,n,th))
            js,th=joined(test,spans,label+str(k)+"T");ct=min(group*per,first+size-k);pub=label+str(k)
            lines.extend([*js,f"theorem {pub} : segment {test} {k} {ct}=true := {th}"])
            checks.append(self.emit(label+"B"+str(k),[dep],lines));batches.append((k,ct,pub))
        js,th=joined(test,batches,label+"T")
        return self.emit(label,checks,[*js,f"theorem {test}_at (i : Nat) (lo : {first}≤i) (hi : i<{first+size}) : {test} i=true :=",
            f"  P25UpperChunks.checkedAt {test} {first} {size} i lo hi {th}"])
def compile_serial(out, modules, deps, rss, resume, stack=524288):
    """Build exact kernel terms one at a time under a measured resident-size limit."""
    dirs=[out,*deps]
    compiler=Path(os.environ.get("LEAN", HERE.parent/"lean-4.24.0-linux/bin/lean"))
    if "version 4.24.0," not in subprocess.check_output([compiler,"--version"],text=True):
        raise RuntimeError("Lean 4.24.0 required")
    for m in modules:
        src=next((d/(m+".lean") for d in [out,HERE,*deps] if (d/(m+".lean")).is_file()),None)
        if src is None:raise RuntimeError("missing source "+m)
        obj=out/(m+".olean")
        imports=re.findall(r"^import ([\w.]+)$",src.read_text(),re.M)
        inputs=[src]
        for name in imports:
            rel=Path(*name.split(".")).with_suffix(".olean")
            inputs+=next(([d/rel] for d in dirs if (d/rel).exists()),[])
        if resume and obj.is_file() and all(i.stat().st_mtime_ns<=obj.stat().st_mtime_ns for i in inputs):
            continue
        print(m,flush=True)
        process=subprocess.Popen([str(compiler),"--root="+str(src.parent),"-j1","-M",str(rss//1024),
            "-s",str(stack),"-o",str(obj),str(src)],env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,dirs))))
        peak=0
        while process.poll() is None:
            try:
                line=re.search(r"^VmRSS:\s+(\d+)",Path(f"/proc/{process.pid}/status").read_text(),re.M)
                if line:peak=max(peak,int(line[1]))
                if peak>rss:
                    process.terminate();process.wait()
                    raise RuntimeError(f"{m} exceeded {rss} KiB RSS, sampled {peak} KiB")
            except FileNotFoundError:pass
            time.sleep(.04)
        if process.returncode:raise subprocess.CalledProcessError(process.returncode,process.args)
        with (out/"mixed-resources.tsv").open("a") as log:print(m,peak,sep="\t",file=log)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("output",type=Path);p.add_argument("--run",action="store_true")
    p.add_argument("--resume",action="store_true");p.add_argument("--dependency",type=Path,action="append",default=[])
    p.add_argument("--rss-kib",type=int,default=970000)
    a=p.parse_args();out=a.output.resolve();out.mkdir(exist_ok=True,parents=True)
    doc,learned=load_packet();bundle=Bundle(out)
    bundle.field("Masks","word",[mask(c) for _,c in doc["inputs"]]+[mask(c) for c,_,_ in learned],1024,8)
    write(out/"mixed-modules.txt","\n".join(bundle.modules)+"\n")
    if a.run:compile_serial(out,bundle.modules,[d.resolve() for d in a.dependency],a.rss_kib,a.resume)
if __name__=="__main__":main()
