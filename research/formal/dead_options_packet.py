"""Build or verify the portable blocker-free option packets (Python standard library).

Default verification reads Tables.lean, checks every geometric premise, writes
a fresh DIMACS per table, runs the pinned Lean distribution's CaDiCaL, and
replays every RUP line. The three compressed JSONL files contain no solver
state and no candidate masks. Run without -O for certificate assertions.
"""
import argparse
from hashlib import sha256
import json
import lzma
from pathlib import Path
import shutil
import subprocess

from bit_rup_slice import backward, header
from dead_options import source
from dead_options_lrat import verify_geometry, check_trace
from three_cap_positive import table_data

HERE = Path(__file__).resolve().parent
TABLES = ["p2_5", "p1_4", "p0_5"]


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def pack(t, base, save):
    rows, targets = source(base,t)
    cnf = base/(t+".dead.cnf")
    trace = save/(t+".dead.lrat")
    n, m = header(cnf)
    with trace.open("rb") as src:
        last = None
        for line in src:
            if line.strip():
                last = line.split(maxsplit=2)
    assert last is not None and last[1]==b"0"
    core, _, stats = backward(trace, int(last[0]), m, True)
    assert m in core and len(rows)==m-1
    name = "dead_options_"+t+".jsonl.xz"
    record=dict(table=t, dimacs_variables=n, goals=list(targets), core_rows=len(core)-1)
    with lzma.open(HERE/name,"wt",preset=6,encoding="ascii",newline="\n") as dst:
        print(json.dumps(record,separators=(",",":")),file=dst)
        for j in sorted(core-{m}):
            cl,tag,x=rows[j-1]
            print(json.dumps([j,cl,tag,x],separators=(",",":")),file=dst)
    return dict(packet=name,bytes=(HERE/name).stat().st_size,sha256=digest(HERE/name),
                upstream={f.name:digest(f) for f in [base/(t+".compact.cnf"),
                base/(t+".compact.facts"),cnf,trace]}, original_rows=m-1,
                original_refutation_core=list(stats),**record)


def verify(t,m,save,solver):
    path=HERE/m["packet"]; assert digest(path)==m["sha256"]
    with lzma.open(path,"rt") as src:
        rec=json.loads(next(src))
        assert all(m[k]==v for k,v in rec.items())
        entries=[json.loads(l) for l in src]
    assert len(entries)==rec["core_rows"]
    ids=[i for i,*_ in entries]
    assert ids==sorted(set(ids)) and 1<=min(ids)<=max(ids)<=m["original_rows"]
    data=[(c,tag,x) for _,c,tag,x in entries]
    verify_geometry(t,data)
    targets=rec["goals"]
    assert len(set(targets))==len(targets) and 0<min(targets)<=max(targets)<=rec["dimacs_variables"]
    assert len(table_data(t)[-1])==rec["dimacs_variables"]
    cnf=save/(t+".portable.cnf")
    with cnf.open("w") as src:
        print("p cnf",rec["dimacs_variables"],len(data)+1,file=src)
        for cl,_,_ in data:print(*cl,0,file=src)
        print(*targets,0,file=src)
    proof=save/(t+".portable.lrat")
    s=subprocess.run([str(solver),"--no-binary","--lrat","-q",str(cnf),str(proof)],
                     stdout=subprocess.PIPE,stderr=subprocess.PIPE)
    if s.returncode!=20:raise RuntimeError(f"{t}: solver returned {s.returncode}")
    last, learned, hints=check_trace(cnf,proof)
    print(t,len(targets),"excluded;",len(data),"geometric inputs;",learned,"checked RUP lines;",
          hints,"checked hints; final ID",last,flush=True)
    return dict(cnf=digest(cnf),lrat=digest(proof),learned=learned,hints=hints,final=last)


if __name__=="__main__":
    if not __debug__:raise RuntimeError("run without -O")
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--pack",action="store_true",help="regenerate from the full geometric formula and LRAT")
    p.add_argument("--base",type=Path,default=HERE/".trivial-search")
    p.add_argument("--work",type=Path,default=HERE/".dead-options")
    default_solver=HERE.parent/"lean-4.24.0-linux/bin/cadical"
    p.add_argument("--solver",type=Path,default=default_solver if default_solver.exists()
                   else Path(shutil.which("cadical") or "cadical"))
    a=p.parse_args();a.work.mkdir(exist_ok=True,parents=True)
    path=HERE/"dead_options_manifest.json"
    if a.pack:
        manifest=dict(schema=1,lean_toolchain=(HERE/"lean-toolchain").read_text().strip(),
                      tables_sha256=digest(HERE/"Tables.lean"),
                      solver_sha256=digest(a.solver),
                      tables={t:pack(t,a.base,a.work) for t in TABLES})
    else:
        manifest=json.loads(path.read_text())
        assert digest(HERE/"Tables.lean")==manifest["tables_sha256"]
    for t in TABLES:
        entry=manifest["tables"][t]; replay=verify(t,entry,a.work,a.solver)
        if a.pack:entry["portable_replay"]=replay
        elif digest(a.solver)==manifest["solver_sha256"]:assert replay==entry["portable_replay"]
    if a.pack:path.write_text(json.dumps(manifest,indent=2)+"\n")
