"""Check a partition of pending original p0_5 geometric input pages using the fast Horn theorem.

Initialize the unaltered packet and its data modules with p05_chart1_fiber.py. This
command builds faster, proposition-preserving replacements only for missing page
objects. The original raw/word/tag tables and all pre-existing receipts are kept.
"""
import argparse
import fcntl
import os
from pathlib import Path
import re
import time
from p05_chart1_reduction import HERE,checked,environment


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("work",type=Path);p.add_argument("fast",type=Path);p.add_argument("--part",default="0/1")
    p.add_argument("--forward",action="store_true");p.add_argument("--sample",type=int)
    p.add_argument("--bridge",type=Path,default=HERE/".p05-chart1/fresh")
    p.add_argument("--lean",type=Path,default=HERE.parent/"lean-4.24.0-linux/bin/lean")
    a=p.parse_args();out=a.work.resolve();fast=a.fast.resolve();lean=a.lean.resolve()
    lane,lanes=map(int,a.part.split("/"))
    if not 0<=lane<lanes: p.error("invalid page lane")
    pages={}
    for src in out.glob("*OriginsP*.lean"):
        if m:=re.fullmatch(r"(.+)OriginsP([0-9]+)\.lean",src.name):pages[int(m[2])]=src
    if not pages:p.error("no generated source pages")
    first=next(iter(pages.values())); prefix=first.name.split("OriginsP")[0]
    data=out/(prefix+"Data.lean")
    size=int(re.search(r"Fiber\.sourceTest keys (\d+) word raw hint",data.read_text())[1])
    mirror=out/".fast-inputs";mirror.mkdir(exist_ok=True)
    # The ordinary terminal replay finds these same already verified dependencies.
    # Never overwrite a potentially distinct library with a matching module name.
    for m in ["P05FastFielddom","P05FastFieldval","P05FastFieldindx","P05FastPathData","P05FastGeometry"]:
        src=fast/(m+".olean"); dest=out/src.name
        if not src.is_file():p.error(f"missing checked {src}")
        try:dest.symlink_to(src)
        except FileExistsError:
            if dest.resolve()!=src.resolve():raise ValueError(f"name collision {dest}")
    env=environment(a.bridge.resolve())
    dirs=[out,fast,HERE/".p14-fiber-complement",HERE/".direct-upper-leaves"]
    env["LEAN_PATH"]=os.pathsep.join(map(str,dirs))+os.pathsep+env["LEAN_PATH"]
    with (out/"P05Chart1FastInput.lock").open("a") as guard:
        fcntl.flock(guard,fcntl.LOCK_EX)
        obj=out/"P05Chart1FastInput.olean"
        if not obj.exists() or obj.stat().st_mtime_ns < (HERE/"P05Chart1FastInput.lean").stat().st_mtime_ns:
            checked(lean,HERE,"P05Chart1FastInput",out,env)
    selected=[a.sample] if a.sample is not None else [j for j in sorted(pages,reverse=not a.forward) if j//128%lanes==lane]
    for j in selected:
        src=pages[j];module=src.stem
        with (out/(module+".lock")).open("a") as guard:
            fcntl.flock(guard,fcntl.LOCK_EX)
            obj=out/(module+".olean")
            if obj.is_file() and obj.stat().st_mtime_ns>=src.stat().st_mtime_ns:continue
            original=src.read_text()
            new="import P05Chart1FastInput\n"+re.sub(
                r"(: segment actual (\d+) (\d+)=true := )by decide \+kernel",
                lambda m:m[1]+f"Census.P05Chart1.Fiber.fastSegment keys {size} word raw hint {m[2]} {m[3]} (by decide +kernel)",
                original)
            if "Fiber.fastSegment" not in new:raise ValueError("unexpected source page")
            (mirror/src.name).write_text(new)
            start=time.monotonic();checked(lean,mirror,module,out,env)
            print("accelerated",j,round(time.monotonic()-start,2),"seconds",flush=True)


if __name__=="__main__": main()
