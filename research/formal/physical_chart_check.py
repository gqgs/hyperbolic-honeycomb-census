"""Run the physical-chart kernel check in dependency order with one bounded Lean process."""
import argparse
import os
from pathlib import Path
import subprocess
from physical_chart_tables import generate

root=Path(__file__).resolve().parent
def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("output",type=Path);p.add_argument("--lean",type=Path,default=root.parent/"lean-4.24.0-linux/bin/lean")
    p.add_argument("--prebuilt",type=Path,action="append",default=[])
    p.add_argument("--audit-only",action="store_true",help="read-only source, direct import, compiler, kernel log and object verification; never rebuild a module")
    p.add_argument("--resume",action="store_true",help="reuse a compiled module if its source and direct imports still match")
    p.add_argument("--first-only",action="store_true",help="stop after the first six-case numeric block for a build-time smoke test")
    p.add_argument("--quotient-data",type=Path,help="include all 33 original projected option dictionaries, using the generated LocalQuotientData.lean here")
    p.add_argument("--part",nargs=2,type=int,metavar=("FIRST","STOP"),help="build a half-open interval of original table indices; there are 33")
    p.add_argument("--frozen",action="store_true",help="require generated inputs to exist identically and skip completed common dependencies for a disjoint table interval")
    p.add_argument("--join-only",action="store_true",help="join 33 already checked table modules, without replaying their numerical checks")
    p.add_argument("--table",help="only build the requested quotient option table, for example 0_0")
    p.add_argument("--stop-module",help="stop after checking the named module")
    a=p.parse_args();o=a.output.resolve();o.mkdir(parents=True,exist_ok=True)
    if a.audit_only:
        a.frozen=True
        a.resume=True
    version=subprocess.check_output([str(a.lean),"--version"],text=True)
    if "version 4.24.0," not in version:raise SystemExit("Use the pinned Lean 4.24.0 compiler")
    generated,counts=generate()
    raw_order=list(generated)
    opts={}
    if a.quotient_data is not None:
        from physical_chart_options import generate as option_sources
        opts,_=option_sources(a.quotient_data)
        tables=[f"{c}_{j}" for c,n in enumerate([6,5,6,16]) for j in range(n)]
        if a.table and a.part:p.error("choose one table or one interval")
        if a.table and a.table not in tables:p.error("unknown original table")
        if a.part and not 0 <= a.part[0] < a.part[1] <= len(tables):p.error("invalid table interval")
        if a.table or a.part:
            chosen=[a.table] if a.table else tables[a.part[0]:a.part[1]]
            names=set()
            for name in chosen:
                prefix=f"GeometricPhysicalChartOpt{name}"
                names.update([prefix,prefix+"Hints",*(prefix+f"B{i}" for i in range(5))])
            opts={k:v for k,v in opts.items() if k in names}
        if a.join_only:
            if a.table or a.part:p.error("the complete join takes all tables")
            opts={"GeometricPhysicalChartDictionaries":opts["GeometricPhysicalChartDictionaries"]}
        generated.update(opts)
    for n,s in generated.items():
        f=o/(n+".lean")
        if not f.is_file() or f.read_text()!=s:
            if a.frozen:raise ValueError(f"frozen input changed: {f}")
            f.write_text(s)
    imports=[o,*([a.quotient_data.resolve()] if a.quotient_data is not None else []),*[v.resolve() for v in a.prebuilt],*[Path(v).resolve() for v in os.environ.get("LEAN_PATH","").split(os.pathsep) if v]]
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,imports)))
    public=["GeometricPhysicalChartWords","GeometricPhysicalChart","GeometricPhysicalChartData","GeometricPhysicalChartChecks",*[m for m in raw_order if m!="GeometricPhysicalChartData"],"GeometricPhysicalChartOriginal"]
    if a.quotient_data is not None:
        public.extend(["GeometricPhysicalChartRelation","GeometricPhysicalChartOptions","GeometricPhysicalChartSources",*opts])
    if a.frozen and (a.part or a.table):public=list(opts)
    if a.join_only:
        if a.quotient_data is None:p.error("--join-only requires --quotient-data")
        public=["GeometricPhysicalChartDictionaries"]
    from hashlib import sha256
    def sha(f):return sha256(f.read_bytes()).hexdigest()
    import json
    source_lines=[];object_lines=[];import_count=0;compiler_hash=sha(a.lean)
    forbidden=("sorryAx","declaration uses 'sorry'","Lean.ofReduceBool","Lean.trustCompiler")
    for name in public:
        generated_source=name in generated;source=(o if generated_source else root)/(name+".lean")
        obj=o/(name+".olean");receipt=o/(name+".receipt.json")
        deps={}
        for line in source.read_text().splitlines():
            if line.startswith("import "):
                d=line.split()[1].replace(".","/")+".olean"
                found=next((p/d for p in imports if (p/d).is_file()),None)
                if found is None:
                    sysroot=Path(subprocess.check_output([str(a.lean),"--print-prefix"],text=True).strip())
                    found=sysroot/"lib/lean"/d
                deps[d]=sha(found)
        inp={"source":sha(source),"compiler":compiler_hash,"imports":deps}
        if a.audit_only:
            if not receipt.is_file() or not obj.is_file() or json.loads(receipt.read_text())!=[inp,sha(obj)]:
                raise SystemExit(f"receipt mismatch: {name}")
            report=(o/(name+".log")).read_text()
            if any(marker in report for marker in forbidden):raise SystemExit(f"untrusted marker: {name}")
            source_lines.append(f"{inp['source']}  {name}.lean\\n")
            object_lines.append(f"{sha(obj)}  {name}.olean\\n")
            import_count+=len(deps)
            continue
        if not (a.resume and receipt.is_file() and obj.is_file() and json.loads(receipt.read_text())==[inp,sha(obj)]):
            with (o/(name+".log")).open("w") as log:
                r=subprocess.run([str(a.lean),"-j1","-M","850","-s","65536","--root="+str(source.parent),"-o",str(obj),str(source)],stdout=log,stderr=subprocess.STDOUT,env=env)
            report=(o/(name+".log")).read_text()
            if r.returncode or any(marker in report for marker in forbidden):raise SystemExit(report)
            receipt.write_text(json.dumps([inp,sha(obj)],sort_keys=True))
        print(name,flush=True)
        if a.stop_module==name:break
        if a.first_only and name=="GeometricPhysicalChartCase0B0":break
    if a.audit_only:
        print(f"{len(source_lines)} checked source/object receipts and {import_count} direct import references")
        print("Source manifest:",sha256("".join(sorted(source_lines,key=lambda s: s.split("  ")[1])).encode()).hexdigest())
        print("Object manifest:",sha256("".join(sorted(object_lines,key=lambda s: s.split("  ")[1])).encode()).hexdigest())
    print("Directed geometric chart counts:",counts,flush=True)

if __name__=="__main__":main()
