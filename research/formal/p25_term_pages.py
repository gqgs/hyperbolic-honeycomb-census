"""Replay bounded p2_5 RUP pages as ordinary Lean kernel proof terms.

Each page uses absolute clause IDs in the geometric input and learned bank.
Compile page Steps independently, then compose Results in increasing order.
The generator supplies resolution arguments. Lean checks every literal and
the actual dictionary at every input and every conclusion.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import lzma
import os
from pathlib import Path
import subprocess
import tempfile
import time

from bit_rup_shared import BASE, P, TOTAL, LEAN, mod, prefix
from p25_original import read_original
from trivial_search_check_upper import take, words

HERE = Path(__file__).resolve().parent
NS = "Census.P25Terms"
OPTIONS = ["set_option maxHeartbeats 0", "set_option maxRecDepth 100000",
           "set_option Elab.async false"]


def name(p, suffix):
    return "P25Terms" + prefix(p) + suffix


def read_pages(packet, start, stop):
    bank = [c for c, _, _ in read_original(packet)]
    path = packet / "p2_5.rup.xz"
    hashes = {s.split()[1]: s.split()[0] for s in (HERE/"trivial_search_upper.sha256").read_text().splitlines()}
    data = path.read_bytes()
    if sha256(data).hexdigest() != hashes[path.name]:
        raise ValueError(path.name)
    stream = words(lzma.decompress(data), b"CRUP1")
    for p in range(stop):
        rows = []
        count = min(P, TOTAL-p*P)
        for _ in range(count):
            goal = tuple(take(stream) for _ in range(take(stream)))
            refs = tuple(take(stream) for _ in range(take(stream)))
            if not refs or min(refs) < 0 or max(refs) >= len(bank):
                raise ValueError("not a backward clause reference")
            if p >= start:
                rows.append(dict(id=len(bank), lits=goal, refs=[dict(id=r,lits=bank[r]) for r in refs]))
            bank.append(goal)
        if p>=start:
            yield p, rows
    if stop*P>=TOTAL and next(stream,None) is not None:
        raise ValueError("trailing RUP row")


def compile_module(out, src, module, text, imports, files, dirs, lean):
    # Include all dynamic JSON inputs, all direct imported objects and the actual
    # compiler in the cache key. Use a fresh output directory for independent replay.
    target = out/(module+".olean")
    stamp = out/(module+".verified")
    digest = sha256(text.encode())
    def add(data):
        digest.update(sha256(data).digest())
    for f, d in sorted(files.items()):
        add(f.encode())
        add(d)
    add(lean.read_bytes())
    for imp in imports:
        dep=next((d/(imp+".olean") for d in dirs if (d/(imp+".olean")).is_file()), None)
        if dep is None:
            raise FileNotFoundError(imp)
        add(dep.read_bytes())
    expected=digest.hexdigest()
    if target.is_file() and stamp.is_file():
        record=json.loads(stamp.read_text())
        if record==[expected,sha256(target.read_bytes()).hexdigest()]:
            return
    src.write_text(text)
    for f, d in files.items():
        (src.parent/f).write_bytes(d)
    t=time.monotonic()
    cmd=[str(lean),"-j1","-s","49152","-M","1750","-o",str(target),src.name]
    r=subprocess.run(cmd,cwd=src.parent,env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,dirs))),
                     capture_output=True,text=True)
    transcript=r.stdout+r.stderr
    if r.returncode or any(v in transcript for v in ["declaration uses 'sorry'","sorryAx","Lean.ofReduceBool","Lean.trustCompiler"]):
        raise RuntimeError(f"{module} exited {r.returncode}\n{transcript}")
    stamp.write_text(json.dumps([expected,sha256(target.read_bytes()).hexdigest()]))
    print(module, f"{time.monotonic()-t:.2f}s", transcript.strip(), flush=True)


def step(out, dirs, lean, width, item):
    p, rows=item
    ns=NS+"."+prefix(p)
    code="Census.P25SharedRup."+prefix(p)+".code"
    imps=["BitRupTermCompiler", mod(p,"Data")]
    data={}
    lines=[*("import "+x for x in imps), *OPTIONS, "namespace "+ns,
           "open Census.BitRup.Terms",f"def rows := Census.P25SharedRup.table {code}","end "+ns]
    for k in range(0,len(rows),width):
        f=f"block{k}.json"
        data[f]=json.dumps(rows[k:k+width],separators=(",",":")).encode()
        lines.append(f'checked_rup_block {ns}.b{k} using {ns}.rows from "{f}"')
    lo=BASE+p*P
    lines += ["namespace "+ns,"open Census.BitRup.Terms",
              f"theorem extend (a : Nat → Bool) (h0 : Prior rows a {lo}) : Prior rows a {lo+len(rows)} := by"]
    for k in range(0,len(rows),width):
        n=min(width,len(rows)-k)
        lines.append(f"  have h{k+n} : Prior rows a {lo+k+n} := @advance rows a {lo+k} {n} h{k} (b{k} a h{k})")
    lines += [f"  exact h{len(rows)}","#print axioms extend","end "+ns,""]
    m=name(p,"Step")
    with tempfile.TemporaryDirectory(dir=out,prefix=m+"-") as tmp:
        compile_module(out,Path(tmp)/(m+".lean"),m,"\n".join(lines),imps,data,dirs,lean)


def result(out, dirs, lean, p, first, bootstrap):
    ns=NS+"."+prefix(p)
    curr="Census.P25SharedRup."+prefix(p)
    old="Census.P25SharedRup."+prefix(p-1) if p else None
    lo=BASE+p*P
    limit=BASE+min((p+1)*P,TOTAL)
    imps=[name(p,"Step"),"BitRupTermTransfer"]
    if p==0:
        prior="(by intro j hj; exact (curry_iff _ _).mpr (by simpa only [rows, table, if_pos (show j<base from hj)] using initial j hj))"
    else:
        if p==first and bootstrap=="shared":
            imps.append(mod(p-1,"Result"))
            earlier=old+".consequence"
        else:
            imps.append(name(p-1,"Result"))
            earlier=NS+"."+prefix(p-1)+".consequence"
        prior=f"(convertPrior _ _ _ {lo} (fun _ hl hh => {curr}.earlier hl hh) ({earlier} a initial))"
    lines=[*("import "+x for x in imps), *OPTIONS,"namespace "+ns,"open Census.BitRup Census.BitRup.Terms Census.P25SharedRup",
           "theorem consequence (a : Nat → Bool)",
           "    (initial : ∀ j < base, Sparse.Satisfies a (Census.P25UpperChunks.original j)) :",
           f"    ∀ j < {limit}, Sparse.Satisfies a (table {curr}.code j) := by",
           f"  have h := extend a {prior}",
           "  exact fun j hj => (curry_iff _ _).mp (h j hj)","#print axioms consequence","end "+ns,""]
    m=name(p,"Result")
    compile_module(out,out/(m+".lean"),m,"\n".join(lines),imps,{},dirs,lean)


def negative_control(out, dirs, lean, packet):
    # Keep the printed parent literals intact but change their claimed ID to the
    # first actual edge-row premise. The false local let must reach the kernel.
    _,rows=next(read_pages(packet,0,1))
    row=rows[0]
    row["refs"][0]["id"]=0
    with tempfile.TemporaryDirectory(dir=out,prefix="negative-") as tmp:
        t=Path(tmp)
        (t/"bad.json").write_text(json.dumps([row]))
        (t/"Tampered.lean").write_text("\n".join(["import BitRupTermCompiler",
            "import P25SharedP0000Data","set_option Elab.async false",
            "def actualRows := Census.P25SharedRup.table Census.P25SharedRup.P0000.code",
            'checked_rup_block bad using actualRows from "bad.json"', ""]))
        r=subprocess.run([str(lean),"-j1","-s","49152","Tampered.lean"],cwd=t,
            env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,dirs))),capture_output=True,text=True)
        msg=r.stdout+r.stderr
        if not (r.returncode and "(kernel) let-declaration type mismatch" in msg):
            raise RuntimeError("wrong-clause negative control did not produce a kernel rejection: "+msg)
        print(msg.strip(),flush=True)


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("packet",type=Path)
    ap.add_argument("out",type=Path)
    ap.add_argument("--deps",type=Path,action="append",required=True)
    ap.add_argument("--lean",type=Path,default=LEAN)
    ap.add_argument("--start",type=int,default=0)
    ap.add_argument("--negative-control", action="store_true", help="check that the kernel rejects a falsified original ID and exit")
    ap.add_argument("--stop",type=int,required=True,help="exclusive 1,024-row page number")
    ap.add_argument("--width",type=int,default=32)
    ap.add_argument("--jobs",type=int,default=1)
    ap.add_argument("--stage",choices=["steps","results","all"],default="all")
    ap.add_argument("--bootstrap",choices=["terms","shared"],default="terms",
                    help="provider of the preceding cumulative Result, when --start is nonzero")
    a=ap.parse_args()
    if not (0<=a.start<a.stop<=(TOTAL+P-1)//P and 0<a.width<=P and a.jobs>0):
        ap.error("invalid page interval, width or workers")
    out=a.out.resolve()
    out.mkdir(parents=True,exist_ok=True)
    lean=a.lean.resolve()
    dirs=[out,*(d.resolve() for d in a.deps)]
    if a.negative_control:
        negative_control(out,dirs,lean,a.packet)
        return
    if a.stage in ("all","steps"):
        # Bound live JSON batches even on Python versions with eager Executor.map.
        with ThreadPoolExecutor(max_workers=a.jobs) as pool:
            pending=[]
            for item in read_pages(a.packet,a.start,a.stop):
                pending.append(pool.submit(step,out,dirs,lean,a.width,item))
                if len(pending)>=a.jobs:
                    pending.pop(0).result()
            for job in pending:
                job.result()
    if a.stage in ("all","results"):
        for p in range(a.start,a.stop):
            result(out,dirs,lean,p,a.start,a.bootstrap)

if __name__=="__main__":
    main()
