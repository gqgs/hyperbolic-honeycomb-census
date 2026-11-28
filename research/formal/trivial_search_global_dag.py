"""Dependency-aware, memory-guarded replay of the same immutable Lean region receipts."""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import fcntl
from hashlib import sha256
import json
import os
from pathlib import Path
import signal
import subprocess
from tempfile import TemporaryDirectory
import time


def available():
    return next(int(x.split()[1]) for x in Path("/proc/meminfo").read_text().splitlines()
                if x.startswith("MemAvailable:"))


class LowMemory(RuntimeError):
    pass


def replay(lean,src,objdir,prebuilt,floor,ceiling):
    with TemporaryDirectory(dir=objdir,prefix=".building-") as temp:
        target=Path(temp)/(src.stem+".olean")
        env=dict(os.environ,LEAN_PATH=os.pathsep.join(str(p) for p in (objdir,*prebuilt)))
        cmd=[str(lean),"-j1","-M900","--root="+str(src.parent),"-o",target,src]
        start=time.monotonic()
        rss=anon=0
        minavail=available()
        with subprocess.Popen(cmd,env=env) as job:
            while job.poll() is None:
                try:
                    vals={s.split(":")[0]:int(s.split()[1]) for s in Path(f"/proc/{job.pid}/status").read_text().splitlines()
                          if s.startswith(("VmRSS:","RssAnon:"))}
                except FileNotFoundError:
                    vals={}
                rss=max(rss,vals.get("VmRSS",0));anon=max(anon,vals.get("RssAnon",0))
                minavail=min(minavail,available())
                if rss>ceiling:
                    job.kill()
                    raise RuntimeError(f"{src.stem} exceeded its RSS ceiling ({rss} KiB)")
                if minavail<floor:
                    job.kill()
                    raise LowMemory(f"{src.stem} paused below the host free-memory floor")
                time.sleep(.1)
            if job.returncode:
                raise RuntimeError(f"Lean failed on {src.stem} ({job.returncode})")
        os.replace(target,objdir/target.name)
        return (time.monotonic()-start,rss,anon,minavail)


def run(lean,plan,out,paths,through,jobs,floor,slots=None,ceiling=1024*1024):
    if ceiling>1024*1024 and jobs!=1:
        raise ValueError("run high-memory symbolic links one at a time")
    out.mkdir(parents=True,exist_ok=True)
    lean=lean.resolve();out=out.resolve();paths=[p.resolve() for p in paths]
    lock=(out/".region-driver.lock").open("a")
    fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
    ver=subprocess.check_output([str(lean),"--version"],text=True).strip()
    if "version 4.24.0" not in ver:raise ValueError("expected pinned Lean 4.24")
    mods=plan.read_text().splitlines()[:through+1]
    names=set(mods);deps={};sources={};digests={}
    for m in mods:
        f=(plan.parent/(m+".lean")).resolve()
        sources[m]=f
        deps[m]=[d for line in f.read_text().splitlines() if line.startswith("import ") for d in line[7:].split()]
    def digest(f):
        st=f.stat();key=(f,st.st_size,st.st_mtime_ns)
        if key not in digests:
            h=sha256()
            with f.open("rb") as stream:
                for part in iter(lambda:stream.read(1024*1024),b""):h.update(part)
            digests[key]=h.hexdigest()
        return digests[key]
    def inputs(m):
        im=[]
        for d in deps[m]:
            f=next((x/(d+".olean") for x in (out,*paths) if (x/(d+".olean")).is_file()),None)
            if f is None:
                if d=="Init" or d=="Std" or d.startswith("Std."):continue
                raise RuntimeError(f"missing {d} for {m}")
            im.append([d,digest(f)])
        return dict(lean=ver,source=digest(sources[m]),imports=im)
    def fresh(m,record):
        j=out/(m+".verified.json");o=out/(m+".olean")
        if not j.is_file() or not o.is_file():return False
        saved=json.loads(j.read_text())
        return saved.get("input")==record and saved.get("object")==digest(o)
    stop=False
    def halt(_s,_f):
        nonlocal stop
        stop=True
    for sig in (signal.SIGTERM,signal.SIGINT):signal.signal(sig,halt)
    done=set();active={};created=0;began=time.monotonic()
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while len(done)<len(mods):
            capacity=jobs if slots is None else max(0,min(jobs,int(slots.read_text().strip())))
            pending={m for m,_ in active.values()}
            for m in mods:
                if m in done or m in pending or not all(d in done for d in deps[m] if d in names):continue
                record=inputs(m)
                if fresh(m,record):done.add(m);continue
                if stop or len(active)>=capacity:continue
                if available()<floor+1024*1024:continue
                print("Checking",m,flush=True)
                active[pool.submit(replay,lean,sources[m],out,paths,floor,ceiling)]=(m,record)
            if not active:
                if stop or len(done)==len(mods):break
                if capacity==0 or available()<floor+1024*1024:time.sleep(1);continue
                raise RuntimeError("no schedulable dependency in plan")
            finished,_=wait(active,timeout=5,return_when=FIRST_COMPLETED)
            for fut in finished:
                m,record=active.pop(fut)
                try:
                    seconds,rss,anon,free=fut.result()
                except LowMemory as err:
                    print(err,flush=True);time.sleep(1);continue
                receipt=out/(m+".verified.json")
                new=out/(m+".verified.json.tmp")
                new.write_text(json.dumps(dict(input=record,object=digest(out/(m+".olean"))),sort_keys=True)+"\n")
                os.replace(new,receipt)
                done.add(m);created+=1
                print(f"{m}: {seconds:.2f}s, {rss} KiB RSS/{anon} anonymous, min available {free} KiB, {len(done)}/{len(mods)}",flush=True)
            if stop and not active:break
    print(f"{len(done)}/{len(mods)} verified, {created} new, {time.monotonic()-began:.2f}s",flush=True)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("lean",type=Path);p.add_argument("plan",type=Path);p.add_argument("output",type=Path)
    p.add_argument("--through",type=int,required=True,help="inclusive zero-based module index")
    p.add_argument("--jobs",type=int,choices=(1,2),default=1)
    p.add_argument("--floor-mib",type=int,default=700)
    p.add_argument("--prebuilt",type=Path,action="append",default=[])
    p.add_argument("--rss-mib",type=int,default=1024,help="use 2048 only for a single final symbolic link")
    p.add_argument("--slots-file",type=Path,help="optional live cap from zero to --jobs")
    a=p.parse_args()
    run(a.lean,a.plan,a.output,a.prebuilt,a.through,a.jobs,a.floor_mib*1024,a.slots_file,a.rss_mib*1024)
