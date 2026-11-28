"""Replay disjoint prefix and suffix pages of the unrestricted p0_5 chart-50 proof.

Both workers check the unchanged Lean source with the kernel. Each suffix olean
has a separate physical output until source, dependencies and output hashes have
been verified. The normal serial driver checks the merged journal and alone
builds the quantitative root.
"""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys
import time

from p05_chart2_dag import emit
from p05_chart2_pack import read
from p05_chart2_whole import small
from p05_chart2_zeros import HERE, WORK, lean_env

NAME="P05Chart2Left"
BASE=["P05Chart2Cut","P05Chart2DAG","P05Chart2DAGFast","P05Chart2DAGArith"]
PATTERN=re.compile(NAME+r"P(\d{4})(?:S\d{2})?$")
LEAN=HERE.parent/"lean-4.24.0-linux/bin/lean"


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def write_json(path,data):
    temp=path.with_suffix(".tmp")
    temp.write_text(json.dumps(data,sort_keys=True))
    temp.replace(path)


def load(path):
    return json.loads(path.read_text()) if path.is_file() else {}


def environment(main):
    env=lean_env()
    upstream=[main,WORK/"release",HERE/".branch-intersections/olean",HERE/".trivial-positive/p0",main]
    env["LEAN_PATH"]=os.pathsep.join(map(str,upstream))+os.pathsep+env["LEAN_PATH"]
    return env


def layout(work,cut):
    main=work/"full-left";side=work/"full-left-suffix"
    main.mkdir(parents=True,exist_ok=True);side.mkdir(parents=True,exist_ok=True)
    candidates=work/"candidates";candidates.mkdir(parents=True,exist_ok=True)
    packet=small("left",candidates)
    keys,rules=read(packet)
    mods=BASE+emit(main,NAME,keys,rules,32,1024,fast=True,arith=True,
                   fuse=True,segments=[(4,256)],indexed_from=4)
    manifest={};groups={"base":[],"prefix":[],"suffix":[]}
    state=sha256((subprocess.check_output([str(LEAN),"--version"],text=True)
                  +environment(main)["LEAN_PATH"]).encode())
    for m in mods:
        source=(HERE if m in BASE else main)/(m+".lean")
        content=source.read_bytes()
        state.update(content)
        manifest[m]=[state.hexdigest(),sha256(content).hexdigest()]
        if m==NAME:continue
        hit=PATTERN.fullmatch(m)
        if not hit:
            groups["base"].append(m)
            continue
        deps=re.findall(rb"^import ([a-zA-Z0-9_]+)$",content,re.M)
        if not deps or any(d.decode() not in groups["base"] for d in deps):
            raise ValueError("a page depends on a nonshared proof module: "+m)
        groups["prefix" if int(hit[1])<cut else "suffix"].append(m)
    if not groups["suffix"] or not groups["prefix"]:raise ValueError("the split requires two nonempty sets of pages")
    plan={"manifest":manifest,"groups":groups,"cut":cut}
    write_json(side/"plan.json",plan)
    return plan


def valid(m,entry,folder,manifest):
    file=folder/(m+".olean")
    return bool(entry and entry[0]==manifest[m][0] and file.is_file() and digest(file)==entry[1])


def kernel(m,main,out):
    src=HERE if m in BASE else main
    obj=out/(m+".olean")
    cmd=[str(LEAN),"-j1","-M700","-s49152","--root=.","-o",str(obj),m+".lean"]
    start=time.monotonic();peak=0
    with subprocess.Popen(cmd,cwd=src,env=environment(main)) as p:
        while p.poll() is None:
            try:status=Path(f"/proc/{p.pid}/status").read_text()
            except FileNotFoundError:status=""
            hit=re.search(r"^RssAnon:\s*(\d+)",status,re.M)
            if hit:peak=max(peak,int(hit[1])//1024)
            if peak>900:
                p.terminate();raise MemoryError(f"{m} exceeded 900 MiB of anonymous memory")
            try:p.wait(timeout=.5)
            except subprocess.TimeoutExpired:pass
        if p.returncode:raise subprocess.CalledProcessError(p.returncode,cmd)
    print("checked",m,"seconds",round(time.monotonic()-start,1),"anon_MiB",peak,flush=True)
    return digest(obj)


def worker(work,group):
    main=work/"full-left";side=work/"full-left-suffix"
    plan=load(side/"plan.json");manifest=plan["manifest"]
    main_journal=load(main/("."+NAME+".replay.json"))
    record=side/(group+".json");checked=load(record)
    out=side if group=="suffix" else main
    for m in plan["groups"][group]:
        if valid(m,main_journal.get(m),main,manifest) or valid(m,checked.get(m),out,manifest):continue
        file=(HERE if m in BASE else main)/(m+".lean")
        if digest(file)!=manifest[m][1]:raise ValueError("source changed: "+m)
        checked[m]=[manifest[m][0],kernel(m,main,out)]
        write_json(record,checked)


def available():
    data=Path("/proc/meminfo").read_text()
    return int(re.search(r"^MemAvailable:\s*(\d+)",data,re.M)[1])//1024


def stop(p):
    if p is not None and p.poll() is None:
        os.killpg(p.pid,signal.SIGTERM)
        try:p.wait(timeout=8)
        except subprocess.TimeoutExpired:
            os.killpg(p.pid,signal.SIGKILL);p.wait()


def coordinate(work):
    side=work/"full-left-suffix";running={};done={};cooldown=0
    logs={g:(side/(g+".log")).open("a") for g in ("prefix","suffix")}
    def start(g):
        cmd=[sys.executable,"-B",str(Path(__file__).resolve()),"--work",str(work),"--worker",g]
        running[g]=subprocess.Popen(cmd,cwd=HERE,stdout=logs[g],stderr=subprocess.STDOUT,start_new_session=True)
        print("started",g,"available_MiB",available(),flush=True)
    try:
        start("prefix")
        while len(done)<2:
            for g in list(running):
                result=running[g].poll()
                if result is not None:
                    del running[g];done[g]=result
                    print("finished",g,"status",result,flush=True)
            free=available()
            if "suffix" not in done:
                if "suffix" in running and free<3584:
                    print("releasing suffix at",free,"MiB",flush=True)
                    stop(running.pop("suffix"));cooldown=time.monotonic()+30
                elif "suffix" not in running and free>=4608 and time.monotonic()>=cooldown:start("suffix")
            if len(done)<2:time.sleep(1)
    finally:
        for p in running.values():stop(p)
        for log in logs.values():log.close()
    if any(done.values()):raise RuntimeError(f"page workers returned {done}")


def handoff(work,plan):
    main=work/"full-left";side=work/"full-left-suffix"
    journal=main/("."+NAME+".replay.json");existing=load(journal);joined={}
    for group,names in plan["groups"].items():
        record=load(side/(group+".json"))
        for m in names:
            if valid(m,existing.get(m),main,plan["manifest"]):
                joined[m]=existing[m];continue
            where=side if group=="suffix" else main
            if not valid(m,record.get(m),where,plan["manifest"]):raise ValueError("missing verified handoff for "+m)
            if where!=main:
                target=main/(m+".olean");temp=target.with_suffix(".handoff")
                if temp.exists():temp.unlink()
                try:os.link(where/(m+".olean"),temp)
                except OSError:shutil.copyfile(where/(m+".olean"),temp)
                temp.replace(target)
                if digest(target)!=record[m][1]:raise ValueError("handoff hash mismatch for "+m)
            joined[m]=record[m]
    if valid(NAME,existing.get(NAME),main,plan["manifest"]):joined[NAME]=existing[NAME]
    write_json(journal,joined)
    print("verified original sources and olean hashes for",len(joined),"modules",flush=True)


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--work",type=Path,default=WORK);ap.add_argument("--cut",type=int,default=55)
    ap.add_argument("--worker",choices=["base","prefix","suffix"])
    a=ap.parse_args();work=a.work.resolve()
    if a.worker:return worker(work,a.worker)
    plan=layout(work,a.cut)
    worker(work,"base")
    coordinate(work)
    handoff(work,plan)
    subprocess.run([sys.executable,"-B",str(HERE/"p05_chart2_whole.py"),"--work",str(work),"--branch","left"],check=True)
    subprocess.run([sys.executable,"-B",str(HERE/"p05_chart2_whole.py"),"--work",str(work),"--join-only"],check=True)


if __name__=="__main__":main()
