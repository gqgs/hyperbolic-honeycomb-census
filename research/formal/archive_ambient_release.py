"""Build the archive-wide ambient lower bound from completed upstream releases.

From formal/ under the pinned lake env:
  python -B archive_ambient_release.py --work /tmp/coxeter-ambient \
    --archive-dir /tmp/coxeter-archive --positive-kernel /tmp/coxeter-positive/kernel \
    --physical-dir /tmp/coxeter-physical --resume

The three upstream paths are the checked original-mask archive realization,
raw positive release, and universal geometric/endpoint release. The driver
regenerates the compact packet, verifies its arithmetic, checks all static
local semantics, and checks the final theorem. --join-only accepts previously
checked --arithmetic-dir and --static-dir. --dependency adds search paths
for a split upstream build. No artifact is sent to an external service.
"""
from pathlib import Path
import argparse
import hashlib
import os
import re
import shutil
import subprocess
import sys
import time

HERE=Path(__file__).resolve().parent
PACKET_SHA="28f15bc6961394fe55f3b7490e856ceebf4c8aa473d33d2d6b242ed27f45aff3"
TABLE_INPUTS={"Tables.lean":"30697b8e98d6393c526907945b8dcce5f1fbb3f6cbe37f82b7a6ad097cb67360",
              "RuntimeData.lean":"3e965936c914287dd9aa19e4875439bb2b2cc54dc9ba5f8a41e6089c23fe0e08"}
GENERIC=["ArchiveEdgeCheck","ArchiveEdgeGeometry","ArchiveEdgeLane","ArchiveColorSound",
         "ArchiveAnchorSound","ArchiveAnchorBridge","ArchiveAnchorLedgerFacts"]
FINAL=["ArchiveAmbient","ArchiveAmbientPresentations","ArchiveAmbientLower"]
ALLOWED={"propext","Classical.choice","Quot.sound"}


def check_module(name,out,dirs,lean,resume):
    source=HERE/(name+".lean")
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[out,*dirs])))
    obj=out/(name+".olean")
    log=out/(name+".log")
    deps=[source]
    for dep in re.findall(r"^import ([\w.]+)$",source.read_text(),re.M):
        path=Path(*dep.split(".")).with_suffix(".olean")
        hit=next((root/path for root in [out,*dirs] if (root/path).is_file()),None)
        if hit:
            deps.append(hit)
    if not (resume and obj.is_file() and log.is_file() and
            obj.stat().st_mtime_ns>=max(f.stat().st_mtime_ns for f in deps)):
        print(name,flush=True)
        with log.open("w") as file:
            proc=subprocess.Popen([lean,"-j1","-M","4096","-s","49152","--root="+str(HERE),
                                   "-o",str(obj),str(source)],cwd=HERE,env=env,stdout=file,
                                  stderr=subprocess.STDOUT)
            while proc.poll() is None:
                try:
                    data=Path(f"/proc/{proc.pid}/status").read_text()
                except FileNotFoundError:
                    continue
                rss=re.search(r"^VmRSS:\s+(\d+)",data,re.M)
                anon=re.search(r"^RssAnon:\s+(\d+)",data,re.M)
                if (rss and int(rss[1])>4194304) or (anon and int(anon[1])>1048576):
                    proc.terminate()
                    proc.wait()
                    raise RuntimeError("geometric worker exceeded its configured limit: "+name)
                time.sleep(.05)
            if proc.returncode:
                raise RuntimeError(name+" failed; see "+str(log))
    report=log.read_text()
    for match in re.findall(r"depends on axioms: \[([^\]]*)\]",report):
        if set(x.strip() for x in match.split(","))-ALLOWED:
            raise RuntimeError("unexpected axiom in "+name+": "+match)
    if "declaration uses 'sorry'" in report:
        raise RuntimeError("incomplete theorem in "+name)
    if name=="ArchiveAmbientLower":
        required=["Census.ArchiveAmbient.Certified."+s for s in ["original_record","distinct_of_models","distinct","lower","attained_lower","presentation_lower"]]
        if not all("'"+n+"' depends on axioms:" in report for n in required):
            raise RuntimeError("missing transitive axiom report for final theorem")
        print(report.strip(),flush=True)


def package(work,low,static,arch,packet):
    """Pin the regenerated arithmetic and semantic proof sources without paths to scratch."""
    sources={}
    project=[*GENERIC,*FINAL,"ArchiveAnchorArithmetic","ArchiveAnchorLedger","ArchiveAnchorStatic"]
    for name in project:
        sources["formal/"+name+".lean"]=HERE/(name+".lean")
    for name in ["archive_ambient_release.py","archive_anchor_static.py","archive_anchor_arithmetic.py",
                 "archive_anchor_support.py","archive_anchor_refinement.py","archive_colors.py",
                 "archive_positive.py","three_cap_positive.py"]:
        sources["formal/"+name]=HERE/name
    for pat in ["AnchorPacket*.lean","ArchiveAnchorPacketRoot.lean"]:
        for source in low.glob(pat):
            sources["arithmetic/"+source.name]=source
    for source in static.glob("ArchiveAnchorStatic*.lean"):
        sources["static/"+source.name]=source
    for name in [*TABLE_INPUTS,"endpoint_generated.sha256","lean-toolchain","lake-manifest.json"]:
        sources["inputs/"+name]=HERE/name
    sources["inputs/anchor-support.json.xz"]=packet
    sources["inputs/named-archive.sha256"]=arch/"archive-sources.sha256"
    manifest=[]
    for key,path in sorted(sources.items()):
        raw=path.read_bytes()
        if path.suffix==".lean" and re.search(rb"\b(?:sorry|admit|axiom|native_decide|sorryAx|trustCompiler|ofReduceBool)\b",raw):
            raise RuntimeError("unexpected proof mechanism in "+key)
        target=work/"proof-sources"/key
        target.parent.mkdir(exist_ok=True,parents=True)
        if not target.is_file() or target.read_bytes()!=raw:
            target.write_bytes(raw)
        manifest.append(hashlib.sha256(raw).hexdigest()+"  "+key)
    raw=("\n".join(manifest)+"\n").encode()
    (work/"proof-sources.sha256").write_bytes(raw)
    print(len(sources),"source/input files; manifest SHA-256",hashlib.sha256(raw).hexdigest(),flush=True)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--work",type=Path,required=True)
    p.add_argument("--archive-dir",type=Path,required=True)
    p.add_argument("--positive-kernel",type=Path,required=True)
    p.add_argument("--physical-dir",type=Path,required=True)
    p.add_argument("--arithmetic-dir",type=Path)
    p.add_argument("--static-dir",type=Path)
    p.add_argument("--packet",type=Path)
    p.add_argument("--dependency",type=Path,action="append",default=[])
    p.add_argument("--join-only",action="store_true")
    p.add_argument("--prepare-only",action="store_true",help="check only the generic physical lemmas after the arithmetic core is available")
    p.add_argument("--numeric-rss-kib",type=int,default=1250000,
                   help="resident-memory limit per serial numerical Lean worker")
    p.add_argument("--resume",action="store_true")
    a=p.parse_args()
    if a.numeric_rss_kib<=0:
        p.error("--numeric-rss-kib must be positive")
    work=a.work.resolve()
    work.mkdir(exist_ok=True,parents=True)
    arch=a.archive_dir.resolve()
    pos=a.positive_kernel.resolve()
    phy=a.physical_dir.resolve()
    low=(a.arithmetic_dir or work/"arithmetic").resolve()
    static=(a.static_dir or work/"static").resolve()
    packet=(a.packet or work/"anchor-support.json.xz").resolve()
    deps=[arch,pos,phy,*[f.resolve() for f in a.dependency]]
    inherited=[Path(x).resolve() for x in os.environ.get("LEAN_PATH","").split(os.pathsep) if x]
    lean=os.environ.get("LEAN") or shutil.which("lean")
    if not lean or "version 4.24.0," not in subprocess.check_output([lean,"--version"],text=True):
        raise RuntimeError("the pinned Lean 4.24.0 toolchain is required")
    def script(name,args):
        subprocess.run([sys.executable,"-B",str(HERE/name),*map(str,args)],cwd=HERE,check=True)
    if any(not (HERE/name).is_file() for name in TABLE_INPUTS):
        script("generate.py",[])
    for name,expected in TABLE_INPUTS.items():
        if hashlib.sha256((HERE/name).read_bytes()).hexdigest()!=expected:
            raise RuntimeError("the local generated table differs from the pinned release: "+name)
    if not a.join_only and not a.prepare_only:
        if not packet.is_file() or hashlib.sha256(packet.read_bytes()).hexdigest()!=PACKET_SHA:
            script("archive_anchor_support.py",["--output",packet])
        script("archive_anchor_arithmetic.py",["--packet",packet,"--output",low,
            "--archive-dir",arch,"--positive-kernel",pos,"--rss-kib",a.numeric_rss_kib,"--run",*(["--resume"] if a.resume else [])])
    if not a.prepare_only and not (low/"ArchiveAnchorPacketRoot.olean").is_file():
        raise RuntimeError("missing checked original-record arithmetic root")
    for name in GENERIC:
        check_module(name,work,[low,*deps,*inherited],lean,a.resume)
    if a.prepare_only:
        print("Checked the generic physical lemmas",flush=True)
        return
    if not a.join_only:
        flags=["--run","--work",static,"--packet",packet,"--layout-dir",low,"--lean",lean]
        if a.resume:
            flags.append("--resume")
        for loc in [work,*deps]:
            flags.extend(["--dependency",loc])
        script("archive_anchor_static.py",flags)
    if not (static/"ArchiveAnchorStaticNamed.olean").is_file():
        raise RuntimeError("missing checked all-table physical semantics root")
    for name in FINAL:
        check_module(name,work,[static,low,*deps,*inherited],lean,a.resume)
    package(work,low,static,arch,packet)
    print("Checked Census.ArchiveAmbient.Certified.lower",flush=True)


if __name__=="__main__":
    main()
