"""Rebuild the original p0_5 mixed-fiber bound with one pinned Lean kernel."""
import argparse
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from p05_mixed_replay import HERE, compile_serial, write


def prepare(out):
    from p05_wide_symmetry import emit
    from p05_fast_paths import generate
    from trivial_search_indices import generate as index
    # Use a scratch emission area: the older transport generator rewrites
    # identically named files. Preserve build receipts when content is unchanged.
    with tempfile.TemporaryDirectory(dir=out) as tmp:
        d=Path(tmp)
        emit(d,"p0_5");generate(d)
        for f in d.glob("*.lean"):
            if f.name.startswith(("P05RelabelG","P05FastField","P05FastPathData")):
                write(out/f.name,f.read_text())
    for table in ("p0_5","p2_5"):
        f="trivial_search_"+table+".lean"
        if not (HERE/f).exists():write(out/f,index(table))
    todo=["P05MixedImages","P05MixedChunks","P05FastGeometry"]
    visited=set();order=[]
    def visit(m):
        if m in visited or m.split(".")[0] in {"Init","Std","Lean"}:return
        visited.add(m)
        f=next((d/(m+".lean") for d in [out,HERE] if (d/(m+".lean")).exists()),None)
        if f is None:raise FileNotFoundError(f"missing source for {m}")
        for child in re.findall(r"^import ([\w.]+)$",f.read_text(),re.M):visit(child)
        order.append(m)
    for m in todo:visit(m)
    return order


def manifest(out):
    lists=["mixed-bootstrap.txt","mixed-modules.txt","mixed-chunk-modules.txt","mixed-semantic-modules.txt"]
    names=set()
    for f in lists:
        names.update((out/f).read_text().splitlines())
    files=[next(d/(m+".lean") for d in (out,HERE) if (d/(m+".lean")).exists()) for m in names]
    files.extend(HERE/f for f in [
        "p05_mixed_core.py","p05_mixed_replay.py","p05_mixed_chunks.py","p05_mixed_semantics.py",
        "p05_mixed_release.py","p05_mixed_13840.xz","P05MixedExact.lean"])
    lines="".join(sha256(f.read_bytes()).hexdigest()+"  "+f.name+"\n" for f in sorted(files,key=lambda p:p.name))
    write(out/"mixed-release.sha256",lines)
    print(f"{len(files)} checked sources/inputs; SHA256 of manifest {sha256(lines.encode()).hexdigest()}",flush=True)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("work",type=Path)
    p.add_argument("--phase",choices=["all","prepare","masks","propagation","semantics","join","inventory"],default="all")
    p.add_argument("--emit-only",action="store_true")
    p.add_argument("--dependency",action="append",type=Path,default=[],help="reuse a previously kernel-checked dependency directory")
    p.add_argument("--rss-kib",type=int,default=1200000)
    p.add_argument("--resume",action="store_true")
    p.add_argument("--exact",action="store_true",help="add the optional join to the separately checked positive lower bound")
    a=p.parse_args();out=a.work.resolve();out.mkdir(parents=True,exist_ok=True)
    if out==HERE or HERE.is_relative_to(out):p.error("use a dedicated output directory")
    deps=[d.resolve() for d in a.dependency]
    run=not a.emit_only
    def call(script,more=()):
        args=[sys.executable,"-B",str(HERE/script),str(out)]
        if run:args+=["--run","--rss-kib",str(a.rss_kib)]
        if a.resume:args+=["--resume"]
        for d in deps:args+=["--dependency",str(d)]
        subprocess.run([*args,*more],cwd=HERE,check=True)
    def stage(name):return a.phase in ("all",name)
    if stage("prepare"):
        order=prepare(out)
        write(out/"mixed-bootstrap.txt","\n".join(order)+"\n")
        if run:
            # Only --dependency permits reuse outside this dedicated directory;
            # with no such option, compile the entire private source closure.
            compile_serial(out,[m for m in order if not any((d/(m+".olean")).is_file() for d in deps)],
                deps,a.rss_kib,a.resume)
    if stage("masks"):call("p05_mixed_replay.py")
    if stage("propagation"):call("p05_mixed_chunks.py")
    if stage("semantics"):call("p05_mixed_semantics.py")
    if stage("join") and run:
        compile_serial(out,["P05MixedUpper"],deps,a.rss_kib,a.resume)
        if a.exact:compile_serial(out,["P05MixedExact"],deps,max(2200000,a.rss_kib),a.resume)
    if stage("inventory"):manifest(out)
if __name__=="__main__":main()
