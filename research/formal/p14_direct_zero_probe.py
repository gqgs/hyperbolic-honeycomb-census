"""Find a small RUP proposal for conjunctions of p1_4 root options using geometric clauses only.

External proof search and core minimization. Every reported core still needs kernel validation.
"""
import argparse
import ast
import json
from hashlib import sha256
import lzma
from pathlib import Path
import re
import subprocess

from bit_rup_slice import backward
from p25_original import ADJACENT, read_original


HERE = Path(__file__).resolve().parent


def signed(x):
    return (x // 2 + 1) * (1 if x % 2 else -1)


def original(folder, full=None):
    if full is not None:
        from dead_options import source
        rules,_=source(full,"p1_4")
    else:
        meta=json.loads((HERE/"dead_options_manifest.json").read_text())["tables"]["p1_4"]
        payload=(HERE/meta["packet"]).read_bytes()
        if sha256(payload).hexdigest()!=meta["sha256"]:
            raise ValueError("dead-option geometry packet SHA-256 mismatch")
        lines=iter(lzma.decompress(payload).splitlines())
        rec=json.loads(next(lines))
        if rec["core_rows"]!=meta["core_rows"]:
            raise ValueError("dead-option geometry size mismatch")
        rules=[json.loads(line)[1:] for line in lines]
        if len(rules)!=rec["core_rows"] or any(k not in {"row","clash","path"} for _,k,_ in rules):
            raise ValueError("unexpected input clause scope")
        if folder is not None:
            rules.extend((list(map(signed,c)),k,h) for c,k,h in read_original(folder,ADJACENT))
    match = re.search(r"^def options : List Nat := (\[.*\])$", (HERE/"DeadOptionsP14.lean").read_text(), re.M)
    known = ast.literal_eval(match[1])
    return rules + [([-x-1], "known", x) for x in [*known, 0]]


def subset_control(folder,solver):
    """A satisfying assignment for the isolated 67,557-clause input bank
    demonstrates exactly why the separate blocker-free source matters."""
    rows=[tuple(map(signed,raw)) for raw,_,_ in read_original(folder,ADJACENT)]
    match=re.search(r"^def options : List Nat := (\[.*\])$",(HERE/"DeadOptionsP14.lean").read_text(),re.M)
    known=[0,*ast.literal_eval(match[1])]
    clauses=[*rows,*[(-i-1,) for i in known],(409,)]
    formula="p cnf 414 "+str(len(clauses))+"\n"+"".join(" ".join(map(str,c))+" 0\n" for c in clauses)
    proc=subprocess.run([str(solver),"-q"],input=formula,capture_output=True,text=True)
    if proc.returncode!=10: raise RuntimeError(f"expected a SAT control, got {proc.returncode}")
    lits=[int(v) for line in proc.stdout.splitlines() if line.startswith("v ") for v in line.split()[1:] if v!="0"]
    values={abs(i):i>0 for i in lits}
    if len(lits)!=414 or set(values)!=set(range(1,415)):
        raise ValueError("incomplete control assignment")
    if not all(any(values[abs(i)]==(i>0) for i in c) for c in clauses):
        raise ValueError("control fails a signed clause")
    print("satisfiable original subset, verified",len(rows),"signed clauses and all",len(known)+1,"units")
    print("positive option mask",hex(sum(1<<(i-1) for i,on in values.items() if on)),flush=True)


def core(out, solver, rows, pass_id, timeout):
    cnf, lrat = out/"probe.cnf", out/"probe.lrat"
    with cnf.open("w") as stream:
        print("p cnf", ADJACENT.options, len(rows), file=stream)
        for clause, _, _ in rows:
            print(*clause, 0, file=stream)
    proc = subprocess.run([str(solver), "--no-binary", "--lrat", "-q", str(cnf), str(lrat)],
                          stdout=subprocess.PIPE, timeout=timeout)
    if proc.returncode != 20:
        raise RuntimeError(f"UNSAT search returned {proc.returncode}")
    last = None
    with lrat.open("rb") as f:
        for line in f:
            step, head, *_ = line.split(maxsplit=2)
            if head == b"0":
                last = int(step)
    if last is None:
        raise ValueError("no final empty clause")
    base, learned, counts = backward(lrat, last, len(rows))
    idx = sorted(base)
    initial = [rows[j-1] for j in idx]
    order = sorted(learned)
    renumber = {old: new for new,old in enumerate([*idx,*order])}
    tape = [[learned[j][0], [renumber[k] for k in learned[j][1]]] for j in order]
    if tape[-1][0]:
        raise ValueError("target not empty")
    print("pass",pass_id,"initial",len(initial),"learned/hints/max",counts,flush=True)
    return initial, tape


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--packet",type=Path, help="optional additional pinned original geometric clause subset")
    p.add_argument("--full-clause-dir",type=Path, help="optional full original geometric CNF and its clause metadata")
    p.add_argument("--subset-control",action="store_true")
    p.add_argument("--work",type=Path)
    p.add_argument("--charts",type=int, nargs="+")
    p.add_argument("--passes",type=int, default=5)
    p.add_argument("--timeout",type=int, default=30)
    p.add_argument("--solver",type=Path, default=HERE.parent/"lean-4.24.0-linux/bin/cadical")
    a=p.parse_args()
    if a.subset_control:
        if a.packet is None:p.error("--subset-control requires --packet")
        subset_control(a.packet,a.solver.resolve());return
    if a.work is None or not a.charts:p.error("provide --work and --charts for proof search")
    out=a.work.resolve()
    out.mkdir(exist_ok=True,parents=True)
    if a.passes<1 or len(set(a.charts))!=len(a.charts) or any(i<0 or i>=414 for i in a.charts):
        p.error("invalid number of passes or option indices")
    rows=original(a.packet,a.full_clause_dir)+[([x+1],"assume",x) for x in a.charts]
    best=None
    for i in range(a.passes):
        initial,tape=core(out,a.solver.resolve(),rows,i,a.timeout)
        proposal=dict(charts=a.charts,initial=initial,learned=tape)
        encoded=json.dumps(proposal,separators=(",",":")).encode()
        if best is None or len(encoded)<best:
            (out/"unsat-core.json.xz").write_bytes(lzma.compress(encoded))
            best=len(encoded)
        if len(initial)==len(rows):
            break
        rows=initial
    print("best decompressed bytes",best,flush=True)


if __name__=="__main__":
    main()
