"""Build pre-generated large raw-to-archive coverage modules one at a time.

Generate the numeric modules with coverage_columns_proper.py or
coverage_columns_permutation.py before building. Supply previously checked
endpoint, archive, projection-map and original-positive object directories.
"""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import time


def compile_modules(out, names, binary, search, num_budget, geom_budget, resume):
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(out),*(str(d.resolve()) for d in search),
               *(d for d in os.getenv("LEAN_PATH","").split(os.pathsep) if d)]))
    version = subprocess.check_output([str(binary),"--version"],text=True)
    if "version 4.24.0," not in version:
        raise ValueError("expected Lean 4.24.0")
    for name in names:
        path=out/(name+".lean")
        if not path.is_file():
            raise FileNotFoundError(path)
        src=path.read_bytes()
        digest=hashlib.sha256(version.encode()+src)
        # Any local predecessor change invalidates the checkpoint. The caller
        # supplies the pinned external object directories from earlier releases.
        for dep in re.findall(r"^import (\S+)\s*$",src.decode(),re.M):
            key=out/(dep+".verified")
            if key.exists():
                digest.update(key.read_bytes())
        ready=out/(name+".verified")
        sig=digest.hexdigest()
        if resume and (out/(name+".olean")).is_file() and ready.is_file() and ready.read_text()==sig:
            continue
        physical = name.endswith(("Geometry","Covered","Geometric","Census"))
        ceiling = geom_budget if physical else num_budget
        logpath=out/(name+".log")
        start=time.monotonic();peak=0
        with logpath.open("w") as log:
            process=subprocess.Popen([str(binary),"-DElab.async=false","-j1","-s","49152",
                "-o",name+".olean",name+".lean"],cwd=out,env=env,stdout=log,stderr=subprocess.STDOUT)
            while process.poll() is None:
                status=Path(f"/proc/{process.pid}/status")
                try:
                    raw=status.read_text()
                except FileNotFoundError:
                    continue
                m=re.search(r"^VmRSS:\s+([0-9]+)",raw,re.M)
                if m:
                    peak=max(peak,int(m[1]))
                if peak>ceiling:
                    process.kill();process.wait()
                    raise MemoryError(f"{name}: sampled {peak} KiB, ceiling {ceiling} KiB")
                time.sleep(.10)
        result=logpath.read_text()
        print(f"{name}: {time.monotonic()-start:.2f}s, {peak} KiB",result.strip(),flush=True)
        if process.returncode or any(k in result for k in ("sorryAx","Lean.ofReduceBool","Lean.trustCompiler")):
            raise RuntimeError(name+" did not pass")
        ready.write_text(sig)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("output",type=Path)
    p.add_argument("--manifest",default="replay.modules")
    p.add_argument("--p25",action="store_true",
                   help="generate and check the entire three-cap trivial-subgroup projection package")
    p.add_argument("--modules",nargs="+")
    p.add_argument("--lean",default="lean")
    p.add_argument("--prebuilt",action="append",type=Path,default=[])
    p.add_argument("--numeric-rss-kib",type=int,default=1250000)
    p.add_argument("--geometry-rss-kib",type=int,default=3750000)
    p.add_argument("--resume",action="store_true")
    a=p.parse_args();out=a.output.resolve()
    binary=Path(shutil.which(a.lean) or a.lean).resolve()
    if a.p25:
        from coverage_columns_proper import emit as proper, PROPER, HERE
        from coverage_columns_permutation import emit as permutations
        if out==HERE or a.modules:
            p.error("--p25 requires a separate output directory and checks all modules")
        out.mkdir(parents=True,exist_ok=True)
        names=proper(out,PROPER)+permutations(out)
        texts=hashlib.sha256()
        for name in names:
            texts.update(name.encode()+b"\0")
            texts.update(hashlib.sha256((out/(name+".lean")).read_bytes()).digest())
        print(f"{len(names)} source modules, SHA-256 {texts.hexdigest()}",flush=True)
        if not a.prebuilt:
            a.prebuilt=[HERE / rel for rel in (
                ".one-release",".one-work",".archive-cover",".archive-positive",
                ".trivial-positive/clean/kernel",".trivial-positive/clean/joins",
                ".trivial-positive/p0",".trivial-positive/p1",".trivial-positive/p2",
                ".trivial-positive",".archive-edge",".anchor-result",".anchor-fast",".anchor-static",".anchor-packet")]
        mathlib=[str(z.resolve()) for z in (HERE/".lake/packages").glob("*/.lake/build/lib/lean")]
        os.environ["LEAN_PATH"]=os.pathsep.join([*mathlib,os.environ.get("LEAN_PATH","")])
    else:
        names=a.modules or (out/a.manifest).read_text().splitlines()
    compile_modules(out,names,binary,a.prebuilt,a.numeric_rss_kib,a.geometry_rss_kib,a.resume)
