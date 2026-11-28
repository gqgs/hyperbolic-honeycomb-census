"""Run independent, absolute-ID scalar RUP Steps against the exact precompiled bank."""
import argparse
import fcntl
import lzma
from hashlib import sha256
import os
import subprocess
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import json
from pathlib import Path
import time

from bit_rup_absolute import P,BASE
from bit_rup_shared import LEAN,TOTAL,build_checked,emit,mod,pages,prefix
from bit_rup_slice import sha

def checked_bank(bank,page,local_out):
    module=mod(page,"Data")
    source=bank/(module+".lean")
    artifact=bank/"olean"/(module+".olean")
    stamp=json.loads((bank/"verified"/(module+".json")).read_text())
    if stamp["source"]!=sha(source) or stamp["object"]!=sha(artifact):
        raise ValueError(f"{module} disagrees with the shared data-build record")
    shadow=local_out/(module+".olean")
    if shadow.exists() and sha(shadow)!=stamp["object"]:
        raise ValueError(f"local {module} shadows the canonical bank")
    return {"source":stamp["source"],"object":stamp["object"]}

def atomic_json(path, content):
    tmp=path.with_suffix(path.suffix+f".{os.getpid()}.tmp")
    tmp.write_text(json.dumps(content,sort_keys=True,indent=2)+"\n");tmp.replace(path)

def one_page(args,k,records):
    lock=args.output/"verified"/(prefix(k)+".steps.lock")
    with lock.open("a") as handle:
        fcntl.flock(handle,fcntl.LOCK_EX)
        return checked_page(args,k,records)

def checked_page(args,k,records):
    raw,hints,refs,noriginal=records
    out=args.output/"olean";state=args.output/"verified"
    bank=checked_bank(args.bank,k,out)
    layout=args.output/(prefix(k)+".steps.layout.json")
    released=args.exact.get(str(k)) if args.exact is not None else None
    if args.exact is not None and released is None:raise ValueError(f"missing released layout for page {k}")
    batch,per=(released[:2] if released is not None else json.loads(layout.read_text()) if layout.exists() else (args.batch,args.per_file))
    steps=args.output/(prefix(k)+".steps.manifest.json")
    begin=time.monotonic();built=0
    while True:
        mods=emit(args.output,k,raw,hints,batch,per,steps_only=True)
        data={"start":BASE+k*P,"stop":BASE+k*P+len(raw),"references":refs,"originals":noriginal,
              "batch":batch,"per_file":per,"bank":bank,"modules":{m:sha(args.output/(m+".lean")) for m in mods}}
        if released is not None and layout_item(data)!=released:
            raise ValueError(f"page {k} disagrees with the released source fingerprints")
        atomic_json(steps,data)
        if not args.build:return
        try:
            for m in mods:
                if args.memory_floor:
                    while available_mib()<args.memory_floor: time.sleep(2)
                built+=build_checked(m,args.output/(m+".lean"),out,[args.bank/"olean",*args.prebuilt],args.lean,state)
        except RuntimeError:
            if released is not None or not m.startswith(mod(k,"Test")) or batch==per==1:raise
            if per>1:per=max(1,per//2)
            else:batch=max(1,batch//2)
            atomic_json(layout,[batch,per])
            print(f"Retry page {k}, {batch} rows/check and {per} checks/module",flush=True)
            continue
        elapsed=time.monotonic()-begin
        receipt={"page":k,"start":data["start"],"stop":data["stop"],"module":mods[-1],
                 "theorem":f"Census.P25SharedRup.{prefix(k)}.extend",
                 "manifest_sha256":sha(steps),"step_sha256":sha(out/(mods[-1]+".olean"))}
        atomic_json(args.output/(prefix(k)+".step.json"),receipt)
        print(f"Verified step {k}: absolute [{data['start']},{data['stop']}), {refs} references, "
              f"{built} new objects in {elapsed:.2f}s",flush=True)
        return

def available_mib():
    with open("/proc/meminfo") as f:
        return next(int(line.split()[1])//1024 for line in f if line.startswith("MemAvailable:"))

def symbolic_compiler(anon_mib,floor_mib,lockpath=None):
    def compile_module(lean,source,out,rss_mib,prebuilt):
        if lockpath is None:return isolated(lean,source,out,rss_mib,prebuilt)
        with lockpath.open("a") as handle:
            fcntl.flock(handle,fcntl.LOCK_EX)
            return isolated(lean,source,out,rss_mib,prebuilt)
    def isolated(lean,source,out,rss_mib,prebuilt):
        while available_mib()<floor_mib: time.sleep(1)
        env=dict(os.environ,LEAN_PATH=os.pathsep.join(str(p.resolve()) for p in (out,*prebuilt)))
        cmd=[str(lean),"-j1","-s","49152","-M","1500","--root="+str(source.parent),"-o",str(out/(source.stem+".olean")),str(source)]
        child=subprocess.Popen(cmd,env=env)
        begin=time.monotonic();rss=anon=file=0;floor=available_mib();violation=None
        while child.poll() is None:
            try:
                lines=Path(f"/proc/{child.pid}/status").read_text().splitlines()
            except FileNotFoundError: break
            fields={line.split(":")[0]:int(line.split()[1]) for line in lines if line.startswith(("VmRSS:","RssAnon:","RssFile:"))}
            rss=max(rss,fields.get("VmRSS",0));anon=max(anon,fields.get("RssAnon",0));file=max(file,fields.get("RssFile",0))
            floor=min(floor,available_mib())
            if rss>1024*rss_mib or anon>1024*anon_mib or floor<floor_mib:
                violation="exceeded RSS/anonymous limit or crossed the available-memory floor"
                child.kill();break
            time.sleep(.025)
        status=child.wait()
        data={"elapsed_seconds":round(time.monotonic()-begin,3),"rss_kib":rss,"anonymous_kib":anon,"file_kib":file,
              "minimum_available_mib":floor,"rss_cap_mib":rss_mib,"anon_cap_mib":anon_mib,"floor_mib":floor_mib,"status":status}
        atomic_json(out.parent/(source.stem+".memory.json"),data)
        print(source.stem+": "+json.dumps(data,sort_keys=True),flush=True)
        if violation or status:raise RuntimeError(violation or f"Lean failed with exit {status}")
        return rss
    return compile_module

def check_receipt(args,k):
    signed=json.loads((args.output/(prefix(k)+".step.json")).read_text())
    manifest=args.output/(prefix(k)+".steps.manifest.json");info=json.loads(manifest.read_text())
    if (signed["manifest_sha256"]!=sha(manifest) or info["bank"]!=checked_bank(args.bank,k,args.output/"olean")
            or signed["step_sha256"]!=sha(args.output/"olean"/(mod(k,"Step")+".olean"))):
        raise ValueError(f"page {k} no longer matches its checked receipt")
    return info

def layout_item(data):
    lines="".join(f"{v}  {k}.lean\n" for k,v in sorted(data["modules"].items()))
    return [data["batch"],data["per_file"],data["references"],data["originals"],data["bank"]["source"],
            sha256(lines.encode()).hexdigest()]

def layout_io(path,mode):
    return lzma.open(path,mode+"t") if path.suffix==".xz" else path.open(mode)

def export_layout(args):
    records={str(k):layout_item(check_receipt(args,k)) for k in range(args.first,args.last+1)
             if not args.checked_only or (args.output/(prefix(k)+".step.json")).is_file()}
    if not records:raise ValueError("no completed page receipts in the requested range")
    payload={"version":1,"problem":"p2_5","pages":records}
    with layout_io(args.export_layout,"w") as out:json.dump(payload,out,sort_keys=True,separators=(",",":"));out.write("\n")
    print(f"{len(records)} checked, machine-independent page layouts; SHA-256 {sha(args.export_layout)}")

def compose_steps(args):
    """Join previously checked page extensions without reevaluating RUP."""
    monitor=symbolic_compiler(args.compose_anon_mib,args.memory_floor,args.symbolic_lock) if args.compose_anon_mib else None
    for k in range(args.first,args.last+1):check_receipt(args,k)
    def name(lo,hi):return f"P25SharedSteps{lo:04}_{hi:04}"
    def ns(lo,hi):return f"I{lo:04}_{hi:04}"
    def join(lo,hi,imports,body):
        previous="(fun _ => 0)" if lo==0 else prefix(lo-1)+".code"
        bound=BASE+min(TOTAL,(hi+1)*P)
        m=name(lo,hi);f=args.output/(m+".lean")
        text="\n".join([*("import "+d for d in imports),"",f"namespace Census.P25SharedRup.{ns(lo,hi)}",
            "open Census.BitRup","theorem advance (a : Nat → Bool)",
            f"    (prior : ∀ i < {BASE+lo*P}, Sparse.Satisfies a (table {previous} i)) :",
            f"    ∀ i < {bound}, Sparse.Satisfies a (table {prefix(hi)}.code i) :=",
            "  "+body,"#print axioms advance",f"end Census.P25SharedRup.{ns(lo,hi)}",""])
        if not f.exists() or f.read_text()!=text:f.write_text(text)
        if args.build:
            build_checked(m,f,args.output/"olean",[args.bank/"olean",*args.prebuilt],
                          args.lean,args.output/"verified",rss_mib=args.compose_rss_mib,runner=monitor)
        return lo,hi,m
    current=[]
    for lo in range(args.first,args.last+1,8):
        hi=min(lo+7,args.last);term="prior"
        for k in range(lo,hi+1):term=f"{prefix(k)}.extend a ({term})"
        current.append(join(lo,hi,[mod(k,"Step") for k in range(lo,hi+1)],term))
    while len(current)>1:
        new=[]
        for j in range(0,len(current),2):
            lo,mid,l=current[j]
            if j+1==len(current):new.append(current[j]);continue
            right,hi,r=current[j+1]
            assert right==mid+1
            body=f"{ns(right,hi)}.advance a ({ns(lo,mid)}.advance a prior)"
            new.append(join(lo,hi,[l,r],body))
        current=new
    print(f"Interval module {current[0][2]}: {ns(args.first,args.last)}.advance",flush=True)
    if args.scalar_seed96:
        m="P25SharedScalarSeed96";target=args.output/(m+".lean")
        target.write_text("\n".join(["import "+current[0][2],"import P25SharedP0015Result","import P25LocalP0096Step",
            "namespace Census.P25SharedRup.ScalarSeed","open Census.BitRup",
            "theorem through96 (a : Nat → Bool)",
            "    (initial : ∀ i < base, Sparse.Satisfies a (Census.P25UpperChunks.original i)) :",
            "    ∀ i < 154288, Sparse.Satisfies a (table P0096.code i) := by",
            "  apply Census.P25LocalMask.P0096.bound a",
            "  intro i hi",
            "  have prior := I0016_0095.advance a (P0015.consequence a initial) i hi",
            "  by_cases small : i < base",
            "  · simpa only [table, if_pos small] using prior",
            "  · have eq := P0096.earlier (Nat.le_of_not_lt small) hi",
            "    simpa only [table,eq] using prior",
            "#print axioms through96","end Census.P25SharedRup.ScalarSeed",""]))
        if args.build:build_checked(m,target,args.output/"olean",[args.bank/"olean",*args.prebuilt],args.lean,
                                    args.output/"verified",rss_mib=args.compose_rss_mib,runner=monitor)
    if args.mixed or args.scalar_marked:
        m=name(args.first,args.last)+("ScalarSelectors" if args.scalar_marked else "Selectors")
        target=args.output/(m+".lean")
        hi=BASE+min(TOTAL,(args.last+1)*P)
        seed_import="P25SharedScalarSeed96" if args.scalar_marked else "P25MixedPrefix"
        seed="Census.P25SharedRup.ScalarSeed.through96" if args.scalar_marked else "Census.P25Mixed.through96"
        result_name="scalar_selectors" if args.scalar_marked else "selectors"
        target.write_text("\n".join(["import "+current[0][2],"import "+seed_import,
            "import P25SharedBankAlignment","import P25UpperOriginal",
            "namespace Census.P25SharedRup."+ns(args.first,args.last),"open Census.BitRup",
            f"theorem {result_name} (ids : List Nat) (sol : ids ∈ Census.fullSolutions Census.p2_5) :",
            f"    ∀ i < {hi}, Sparse.Satisfies (Census.TrivialMask.mask ids).testBit (Bank.row i) := by",
            "  intro i small",f"  rw [Bank.row_{prefix(args.last)} i small]",
            f"  exact advance _ ({seed} _ (Census.P25UpperChunks.original_valid ids sol)) i small",
            "#print axioms "+result_name, "end Census.P25SharedRup."+ns(args.first,args.last),""]))
        if args.build:build_checked(m,target,args.output/"olean",[args.bank/"olean",*args.prebuilt],args.lean,
                                    args.output/"verified",rss_mib=args.compose_rss_mib,runner=monitor)

def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("output",type=Path);cli.add_argument("--bank",type=Path,required=True)
    cli.add_argument("--directory",type=Path,required=True)
    cli.add_argument("--first",type=int,required=True);cli.add_argument("--last",type=int,required=True)
    cli.add_argument("--jobs",type=int,default=1);cli.add_argument("--batch",type=int,default=16)
    cli.add_argument("--per-file",type=int,default=8)
    cli.add_argument("--layout",type=Path,help="reproduce a released exact page grouping and source hashes")
    cli.add_argument("--export-layout",type=Path,help="export checked machine-independent reduction layouts and generated-source fingerprints")
    cli.add_argument("--checked-only",action="store_true",help="export only already checked pages from a possibly discontinuous interval")
    cli.add_argument("--compose-only",action="store_true",help="join previously checked steps without numerical replay")
    cli.add_argument("--scalar-seed96",action="store_true",help="join scalar pages 16..95 to the independently checked local page 96")
    cli.add_argument("--scalar-marked",action="store_true",help="use the scalar-only page-96 seed in place of the typed seed")
    cli.add_argument("--mixed",action="store_true",help="instantiate a range beginning at page 97 with the checked mixed page-96 and original selector roots")
    cli.add_argument("--symbolic-lock",type=Path,help="shared advisory lock path for isolating large symbolic jobs")
    cli.add_argument("--compose-anon-mib",type=int,default=0,help="enable per-process anonymous-memory and system-floor monitoring for a symbolic join")
    cli.add_argument("--compose-rss-mib",type=int,default=1120,help="RSS cap for the single symbolic interval join worker")
    cli.add_argument("--memory-floor",type=int,default=0,help="optional minimum MemAvailable MiB to launch the next checked invocation")
    cli.add_argument("--prebuilt",action="append",default=[],type=Path);cli.add_argument("--lean",type=Path,default=LEAN)
    cli.add_argument("--build",action="store_true")
    a=cli.parse_args();last=(TOTAL-1)//P
    if not 0<=a.first<=a.last<=last or min(a.jobs,a.batch,a.per_file)<1 or a.memory_floor<0:
        cli.error("invalid inclusive page range, reduction layout or worker count")
    a.output.mkdir(parents=True,exist_ok=True)
    for d in ["olean","verified"]:(a.output/d).mkdir(exist_ok=True)
    if a.mixed and a.scalar_marked:cli.error("select only one marked seed")
    if (a.mixed or a.scalar_marked) and (not a.compose_only or a.first!=97):cli.error("marked replay requires --compose-only starting at page 97")
    if a.scalar_seed96 and (not a.compose_only or (a.first,a.last)!=(16,95)):cli.error("--scalar-seed96 requires a completed interval 16..95")
    if a.checked_only and not a.export_layout:cli.error("--checked-only requires --export-layout")
    if a.export_layout:export_layout(a);return
    if a.compose_only:
        compose_steps(a);return
    a.exact=None
    if a.layout:
        with layout_io(a.layout,"r") as inp:payload=json.load(inp)
        if (payload["version"],payload["problem"])!=(1,"p2_5"):cli.error("unknown released layout")
        a.exact=payload["pages"]
    with ThreadPoolExecutor(max_workers=a.jobs) as pool:
        pending=set()
        stream=pages(a.directory,min(TOTAL,(a.last+1)*P),skip_before=a.first*P)
        for k,record in enumerate(stream,start=a.first):
            while len(pending)>=a.jobs:
                finished,pending=wait(pending,return_when=FIRST_COMPLETED)
                for f in finished:f.result()
            pending.add(pool.submit(one_page,a,k,record))
        for f in pending:f.result()

if __name__=="__main__":main()
