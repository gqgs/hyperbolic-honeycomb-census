"""Release replay for the three trivial-subgroup positive bounds.

From research/coxeter-generalization run

    python3 formal/trivial_positive_release.py --output /tmp/coxeter-positive --rss-kib 1700000

Requires Python 3, a C++17 compiler (CXX), and Lean 4.24.0 (lean on PATH
or an explicit LEAN binary). Builds with a single Lean worker, using
only the staged source, the selected output directory, and standard Lean
libraries. The command raises the per-worker memory allowance for the
one-cap case. --resume keeps checked modules whose source and local imports
have not changed. --prepare-only regenerates tables and positive masks
without invoking Lean. --tables p2_5 limits the replay to one table.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
COUNTS={"p2_5":31912,"p0_5":28354,"p1_4":29160}
NAMES=tuple(COUNTS)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def copy(path, target):
    target.parent.mkdir(parents=True,exist_ok=True)
    if not target.is_file() or digest(path)!=digest(target):
        shutil.copy2(path,target)


def pinned_module(kernel, tables):
    namespaces=["TrivialPositive"+p.upper().replace("_","")+"N"+str(COUNTS[p]) for p in tables]
    release="TrivialPositiveRelease"+"".join(p.upper().replace("_","") for p in tables)
    statements=[f"{COUNTS[p]} ≤ (fullSolutions {p}).length" for p in tables]
    term=namespaces[-1]+".countLower"
    for ns in reversed(namespaces[:-1]):
        term=f"⟨{ns}.countLower,{term}⟩"
    text="\n".join([*["import "+ns+"Positive" for ns in namespaces],"namespace Census."+release,
        "theorem lowerBounds : "+" ∧ ".join(statements)+" :=", "  "+term,
        "#print axioms lowerBounds","end Census."+release,""])
    source=kernel/(release+".lean")
    if not source.is_file() or source.read_text()!=text:
        source.write_text(text)
    return release


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--output",type=Path,required=True)
    cli.add_argument("--tables",nargs="+",choices=NAMES,default=NAMES)
    cli.add_argument("--resume",action="store_true")
    cli.add_argument("--rss-kib",type=int,default=1700000,help="per-worker RSS budget in KiB")
    cli.add_argument("--prepare-only",action="store_true")
    args=cli.parse_args()
    out=args.output.resolve()
    stage=out/"source"
    formal=stage/"formal"
    # The staging directory contains no precompiled Lean module. Tables.lean
    # is always regenerated from the repository's geometric table generator.
    extra=["lean-toolchain","Fixture.lean","generate.py","three_cap_positive.py",
           "trivial_search.py","trivial_search.cpp","trivial_positive.py",
           "trivial_positive_planes.py","trivial_positive_kernel.py"]
    seen=set()
    def local(mod):
        if mod in seen or mod=="Tables":
            return
        seen.add(mod)
        source=HERE/(mod+".lean")
        extra.append(source.name)
        for dep in re.findall(r"^import (\w+)$",source.read_text(),re.M):
            if (HERE/(dep+".lean")).exists():
                local(dep)
    local("TrivialMaskTables")
    local("TrivialPositiveOrder")
    for name in extra:
        copy(HERE/name,formal/name)
    assets=["audit_geometry.py","census_audit_fixture.json","paper/witnesses.txt.xz"]
    for name in assets:
        copy(ROOT/name,stage/name)
    env=dict(os.environ)
    env.pop("LEAN_PATH",None)
    if not env.get("LEAN"):
        bundled=ROOT/"lean-4.24.0-linux"/"bin"/"lean"
        if bundled.is_file():
            env["LEAN"]=str(bundled)
    inputs={name:digest(stage/name) for name in [*assets,"formal/generate.py","formal/Fixture.lean"]}
    metadata=out/"table-inputs.json"
    table=formal/"Tables.lean"
    cached=json.loads(metadata.read_text()) if metadata.is_file() else {}
    if not (args.resume and cached.get("inputs")==inputs and table.is_file()
            and cached.get("table")==digest(table)):
        subprocess.run([sys.executable,"generate.py"],cwd=formal,env=env,check=True)
        metadata.write_text(json.dumps({"inputs":inputs,"table":digest(table)},sort_keys=True)+"\n")
    candidates=out/"masks"
    subprocess.run([sys.executable,"trivial_search.py",*args.tables,"--output",str(candidates)],
                   cwd=formal,env=env,check=True)
    # Pin the requested release; individual certificate generators can also
    # prove useful lower bounds for partial inputs.
    for problem in args.tables:
        count=len((candidates/(problem+".masks")).read_bytes().splitlines())
        if count!=COUNTS[problem]:
            raise RuntimeError(f"{problem}: expected {COUNTS[problem]} candidate rows, saw {count}")
    if args.prepare_only:
        print("Staged inputs and regenerated candidate masks.",flush=True)
        return
    # All three kernels share the generics built from the staged source.
    # Each generated problem module has a case-specific name.
    for i,problem in enumerate(args.tables):
        cmd=[sys.executable,"trivial_positive_kernel.py",problem,"--input",str(candidates),
             "--output",str(out/"kernel"),"--planes","--shard","1","--bootstrap","--run",
             "--rss-kib",str(args.rss_kib)]
        if i or args.resume:
            cmd.append("--resume")
        subprocess.run(cmd,cwd=formal,env=env,check=True)
    kernel=out/"kernel"
    release=pinned_module(kernel,list(dict.fromkeys(args.tables)))
    # A release succeeds only if Lean checks these fixed numerical statements.
    join=("from pathlib import Path; import sys; from trivial_positive_kernel import replay; "
          "replay(Path(sys.argv[1]),[sys.argv[2]],isolated=True,rss_kib=int(sys.argv[3]))")
    subprocess.run([sys.executable,"-c",join,str(kernel),release,str(args.rss_kib)],
                   cwd=formal,env=env,check=True)


if __name__=="__main__":
    main()
