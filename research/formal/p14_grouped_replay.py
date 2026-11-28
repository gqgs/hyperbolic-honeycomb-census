"""Kernel-check the shared original p1_4 implication bank and selected counting trees."""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time

from p14_grouped_generator import BASE as GROUP, FIBERS, HERE, generate
from p25_sparse_final import BASE

ALLOWED = {"propext","Classical.choice","Quot.sound"}
PROJECT = ["GroupedRowTree","P14GroupedLegacy","P14GroupedControls"]
CACHE = [".direct-upper-leaves/three409", ".direct-upper-leaves/two-409",
         ".direct-upper-leaves/frontier-1-409", ".direct-upper-leaves/zero408full",
         ".direct-upper-leaves/zero408cert", ".direct-upper-leaves/zero2x409",
         ".direct-upper-leaves", ".p14-direct/checked", ".p14-root-fresh",
         ".upper-original-14", ".dead-options", ".one-release", *BASE]


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def free_mib():
    mem=Path("/proc/meminfo").read_text()
    return int(re.search(r"^MemAvailable:\s+(\d+)",mem,re.M)[1])//1024


def release(work,targets,options):
    lean=shutil.which(options.lean) or str(HERE.parent/"lean-4.24.0-linux/bin/lean")
    lean=str(Path(lean).resolve())
    version=subprocess.check_output([lean,"--version"],text=True)
    if "version 4.24.0," not in version:raise ValueError("expected pinned Lean 4.24.0")
    mods=json.loads((work/"modules.json").read_text())
    paths={n:HERE/(n+".lean") for n in PROJECT}
    hashes={line.split()[1]:line.split()[0] for line in (work/"sources.sha256").read_text().splitlines()}
    if sorted(hashes)!=sorted(n+".lean" for n in mods) or len(set(mods))!=len(mods):
        raise ValueError("incomplete generated-source manifest")
    for n in mods:
        path=work/(n+".lean")
        if digest(path)!=hashes[path.name]:raise ValueError("generated source mismatch: "+n)
        paths[n]=path
    dirs=[*options.dependency,*(HERE/d for d in CACHE),*HERE.glob(".lake/packages/*/.lake/build/lib/lean")]
    dirs=list(dict.fromkeys(d.resolve() for d in dirs))
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[work,*dirs])))
    sources={}; graph={}; extern={}; signatures={}
    def visit(n):
        if n in graph:return
        if n not in paths:raise ValueError("missing requested module "+n)
        src=paths[n].read_bytes()
        stripped=re.sub(rb"/-.*?-/|--[^\n]*",b" ",src,flags=re.S)
        if re.search(rb"\b(?:sorry|admit|axiom|native_decide|sorryAx|ofReduceBool|trustCompiler)\b",stripped):
            raise ValueError("unsupported source instruction in "+n)
        sources[n]=src
        imports=re.findall(r"^import (\S+)\s*$",src.decode(),re.M)
        graph[n]=[m for m in imports if m in paths]
        fingerprint=sha256(version.encode()+b"\0"+src)
        for m in imports:
            if m in paths:
                visit(m); key=signatures[m]
            else:
                if m not in extern:
                    f=next((d/(m+".olean") for d in dirs if (d/(m+".olean")).is_file()),None)
                    if f is None:raise ValueError("missing imported object "+m)
                    extern[m]=digest(f)
                key=extern[m]
            fingerprint.update(bytes.fromhex(key))
        signatures[n]=fingerprint.hexdigest()
    for n in targets:visit(n)
    order=[n for n in [*PROJECT,*mods] if n in graph]
    def receipt(n):return work/(n+".receipt.json")
    def completed(n):
        f=receipt(n);obj=work/(n+".olean")
        if not f.is_file() or not obj.is_file():return False
        r=json.loads(f.read_text())
        return r["inputs"]==signatures[n] and r["object"]==digest(obj)
    done={n for n in order if completed(n)}
    remaining=[n for n in order if n not in done]
    def compile_one(n):
        path=paths[n];log=work/(n+".log");tmp=work/(n+".build.olean")
        t=time.monotonic();peak=0
        with log.open("w") as out:
            proc=subprocess.Popen([lean,"--root="+str(path.parent),"-DElab.async=false","-j1","-s","49152",
                "-M",str(options.rss_kib//1024),"-o",str(tmp),str(path)],env=env,
                stdout=out,stderr=subprocess.STDOUT)
            try:
                while proc.poll() is None:
                    try:s=Path(f"/proc/{proc.pid}/status").read_text()
                    except FileNotFoundError:continue
                    v=re.search(r"^VmRSS:\s+(\d+)",s,re.M)
                    if v:peak=max(peak,int(v[1]))
                    if peak>options.rss_kib:raise MemoryError(f"{n}: {peak} KiB")
                    time.sleep(.15)
            finally:
                if proc.poll() is None:proc.terminate();proc.wait()
        report=log.read_text()
        if proc.returncode!=0 or any(v in report for v in ["declaration uses 'sorry'","sorryAx","ofReduceBool","trustCompiler"]):
            raise RuntimeError(n+" failed: "+report[-1600:])
        for axioms in re.findall(r"depends on axioms:\s*\[([^\]]*)\]",report):
            if {v.strip() for v in axioms.split(",") if v.strip()}-ALLOWED:
                raise ValueError(n+" unexpected axioms: "+axioms)
        if n in targets and "#print axioms" in sources[n].decode() and "depends on axioms:" not in report:
            raise ValueError(n+" missing terminal axiom report")
        obj=work/(n+".olean");tmp.replace(obj)
        result=dict(inputs=signatures[n],object=digest(obj),rss=peak,seconds=round(time.monotonic()-t,2))
        r=receipt(n);temp=r.with_suffix(".tmp");temp.write_text(json.dumps(result));temp.replace(r)
        return result
    print("targets",targets,"required",len(order),"already certified",len(done),flush=True)
    active={}; checked=0
    with ThreadPoolExecutor(options.jobs) as pool:
        while remaining or active:
            ready=[n for n in remaining if all(m in done for m in graph[n])]
            slots=options.jobs-len(active)
            if active and free_mib()<options.reserve_mib:slots=0
            for n in ready[:slots]:
                remaining.remove(n);active[pool.submit(compile_one,n)]=n
            if not active:
                if remaining:raise RuntimeError("cyclic module dependencies")
                break
            for fut in wait(active,return_when=FIRST_COMPLETED)[0]:
                name=active.pop(fut);r=fut.result();done.add(name);checked+=1
                if name in targets or checked%25==0:
                    print(f"{len(done)}/{len(order)} {name}: {r['seconds']}s, {r['rss']} KiB",flush=True)
                if name in targets:print((work/(name+".log")).read_text(),end="",flush=True)
    for n in targets:
        if not completed(n):raise ValueError("missing terminal receipt: "+n)
    print("certified",*targets,flush=True)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("work",type=Path)
    p.add_argument("--generate",type=Path,metavar="ORIGINAL_PACKET")
    p.add_argument("--target",action="append",default=[])
    p.add_argument("--dependency",type=Path,action="append",default=[])
    p.add_argument("--lean",default="lean")
    p.add_argument("--jobs",type=int,choices=range(1,7),default=2)
    p.add_argument("--rss-kib",type=int,default=1800000)
    p.add_argument("--reserve-mib",type=int,default=3000)
    a=p.parse_args();out=a.work.resolve()
    if out==HERE or HERE.is_relative_to(out) or a.rss_kib<1:raise ValueError("invalid build directory or limit")
    if a.generate:generate(out,a.generate.resolve(),FIBERS)
    targets=a.target or [f"{GROUP}I{i}J{j}Upper" for i,j in FIBERS]
    release(out,targets,a)

if __name__=="__main__":main()
