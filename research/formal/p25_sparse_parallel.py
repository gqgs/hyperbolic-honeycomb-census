"""Replay a disjoint interval of sparse numerical pages and relay verified objects."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import threading
import time

from trivial_search_global_dag import run


def verify(lean, source, destination, first, last, jobs, paths, slots):
    plan_names=(source/"P25Sparse.numeric").read_text().splitlines()
    if not 0 <= first <= last < len(plan_names):
        raise ValueError("invalid numerical page interval")
    pages=plan_names[first:last+1]
    dest=destination.resolve()
    staged=dest/f"interval-{first}-{last}"
    staged.mkdir(parents=True,exist_ok=True)
    for m in pages:
        # A restart can reuse receipts already relayed by the same interval.
        original=dest/(m+".verified.json")
        peer=staged/original.name
        if original.exists() and (not peer.exists() or original.read_bytes()!=peer.read_bytes()):
            raise ValueError("the interval overlaps a different completed computation")
    if slots and int(slots.read_text().strip())!=1:
        raise ValueError("expected one earlier worker")
    plan=source/f"interval-{first}-{last}.modules"
    plan.write_text("\n".join(reversed(pages))+"\n")
    done=threading.Event()
    relayed=set()
    errors=[]

    def monitor():
        try:
            while True:
                # Pause the earlier sequential worker before it could reach our interval.
                # The 3-page margin also permits one page already being checked.
                if slots and first>=3 and (dest/(plan_names[first-3]+".verified.json")).exists() and len(relayed)<len(pages):
                    update(slots,"0\n")
                for m in pages:
                    if m in relayed:continue
                    rec=staged/(m+".verified.json")
                    if not rec.exists():continue
                    obj=staged/(m+".olean");data=json.loads(rec.read_text())
                    if sha256(obj.read_bytes()).hexdigest()!=data["object"]:
                        raise ValueError("receipt checksum mismatch")
                    for file in [obj,rec]:
                        target=dest/file.name;temp=dest/("."+file.name+".relay")
                        temp.unlink(missing_ok=True)
                        os.link(file,temp);os.replace(temp,target)
                    relayed.add(m)
                if done.is_set():break
                time.sleep(.4)
        except BaseException as err:
            errors.append(err)
    def update(path,val):
        if path.exists() and path.read_text()==val:return
        tmp=path.with_suffix(".relay-tmp");tmp.write_text(val);os.replace(tmp,path)
    thread=threading.Thread(target=monitor);thread.start()
    try:
        run(lean,plan,staged,paths,len(pages)-1,jobs,700*1024)
    finally:
        done.set();thread.join()
    if errors:raise errors[0]
    if len(relayed)!=len(pages):raise RuntimeError("incomplete receipt transfer")
    if slots:update(slots,"1\n")
    print(f"Relayed {len(pages)} disjoint kernel receipts for pages {first} through {last}.")


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("lean",type=Path);p.add_argument("source",type=Path);p.add_argument("destination",type=Path)
    p.add_argument("first",type=int);p.add_argument("last",type=int)
    p.add_argument("--jobs",type=int,choices=[1,2],default=1);p.add_argument("--earlier-slots",type=Path)
    a=p.parse_args();paths=[Path(x) for x in os.environ.get("LEAN_PATH","").split(os.pathsep) if x]
    verify(a.lean,a.source,a.destination,a.first,a.last,a.jobs,paths,a.earlier_slots)
