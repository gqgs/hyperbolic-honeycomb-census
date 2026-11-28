"""Replay option-row splitting and unit-propagation on universal compact clauses.

Model blockers are omitted. No computed masks, learned clauses, solver or numerical
reference count enter the upper search. A complete model contributes at most one.
"""
from argparse import ArgumentParser
import os
import lzma
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from time import monotonic

from three_cap_positive import table_data
from trivial_search_compact import HERE, NAMES, read_rows, read_facts


def run(name, base, executable, temporary, threshold, learn, probes, audit, dictionary, proof_dir):
    *_, rows, options = table_data(name)
    inputs = []
    packet=[] if proof_dir else None
    for clause, (kind, hint) in zip(read_rows(base/(name+".compact.cnf")),
                                  read_facts(base/(name+".compact.facts")),strict=True):
        if kind!="block":
            inputs.append(clause)
            if packet is not None: packet.append([clause,kind,hint])
    f=temporary/name
    with f.open("w") as out:
        print(len(options),len(rows),len(inputs),file=out)
        for row in rows:print(len(row),*row,file=out)
        for row in inputs:print(len(row),*row,file=out)
    with f.open() as inp:
        before=monotonic()
        cmd=[executable,str(threshold),str(int(learn)),str(probes),str(int(audit)),str(int(dictionary))]
        if proof_dir:
            proof_dir.mkdir(exist_ok=True,parents=True)
            prefix=proof_dir/name
            cmd.append(str(prefix))
            with lzma.open(str(prefix)+".inputs.xz","wt",preset=6) as stream:
                for entry in packet: print(json.dumps(entry,separators=(",",":")),file=stream)
        data=subprocess.run(cmd,stdin=inp,text=True,check=True,stdout=subprocess.PIPE)
    print(name,data.stdout.strip(),f"{monotonic()-before:.3f} s",flush=True)


if __name__=="__main__":
    p=ArgumentParser(description=__doc__)
    p.add_argument("tables",choices=NAMES,nargs="+")
    p.add_argument("--lookahead",type=int,default=0,help="probe this many candidate rows during conflict-learning search")
    p.add_argument("--audit",action="store_true",help="independently replay every proposed learned RUP clause")
    p.add_argument("--dictionary",action="store_true",help="share and independently check RUP implications for rows, conflicts and complete terminal covers")
    p.add_argument("--proof-dir",type=Path,help="write independent whole-upper RUP, row and original fact inputs")
    p.add_argument("--learn",action="store_true",help="derive and reuse universal decision-core clauses from traced conflicts")
    p.add_argument("--threshold",type=int,choices=range(61),default=0,help="factor and cache conditioned formulas with at most this many variables")
    p.add_argument("--base",type=Path,default=HERE/".trivial-search")
    args=p.parse_args()
    if args.proof_dir and not (args.learn and args.dictionary):
        p.error("--proof-dir requires --dictionary --learn")
    if args.threshold and args.learn:
        p.error("component factoring and conflict-learning are independent modes")
    if (args.audit or args.lookahead or args.dictionary) and not args.learn:
        p.error("--audit, --dictionary and --lookahead require --learn")
    with TemporaryDirectory(prefix="coxeter-bcp-") as tmp:
        root=Path(tmp);exe=root/"count"
        subprocess.run([os.environ.get("CXX","c++"),"-O3","-Wall","-Wextra","-std=c++17",
                        str(HERE/"trivial_search_bcp.cpp"),"-o",exe],check=True)
        for table in args.tables:run(table,args.base,exe,root,args.threshold,args.learn,args.lookahead,args.audit,args.dictionary,args.proof_dir)
