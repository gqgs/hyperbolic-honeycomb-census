"""Regenerate the full blocker-free DIMACS from the archived compact sources.

This optional path reproduces the full-input hashes in dead_options_manifest.json.
Review of the portable proof itself requires only dead_options_packet.py and its
three compressed JSONL packets. A proposed option is used only in the final
disjunction. Every clause marked as a candidate blocker is removed.

After producing the original .compact.cnf/.compact.facts files:
  python dead_options_source.py
  python dead_options.py
  c++ -O2 -std=c++17 dead_options.cpp -o .dead-options/extract
  for t in p2_5 p1_4 p0_5; do .dead-options/extract .trivial-search/$t.dead.cnf .dead-options/$t.trace 1 1200; done
  python dead_options_rup.py p0_5 p2_5 --budget 260
"""
import argparse
import json
from pathlib import Path
from tempfile import NamedTemporaryFile

from dead_options_packet import HERE, TABLES, digest


def rebuild(t,entry,folder,out):
    paths=[folder/(t+s) for s in [".compact.cnf",".compact.facts"]]
    wanted=entry["upstream"]
    assert all(digest(p)==wanted[p.name] for p in paths)
    dest=out/(t+".dead.cnf")
    if dest.exists():
        if digest(dest)!=wanted[dest.name]:raise ValueError(f"existing digest differs: {dest}")
        print(t,"already matches",wanted[dest.name]);return
    with NamedTemporaryFile(mode="wt",dir=out,delete=False) as dst:
        temp=Path(dst.name)
        print("p cnf",entry["dimacs_variables"],entry["original_rows"]+1,file=dst)
        with paths[0].open() as cnf,paths[1].open() as facts:
            assert next(cnf).startswith("p cnf ")
            for i,(line,fact) in enumerate(zip(cnf,facts,strict=True)):
                tag,_=json.loads(fact)
                if tag!="block":dst.write(line)
        print(*entry["goals"],0,file=dst)
    if digest(temp)!=wanted[dest.name]:
        temp.unlink();raise ValueError(f"generated digest differs: {dest}")
    temp.replace(dest)
    print(t,wanted[dest.name],flush=True)


if __name__=="__main__":
    if not __debug__:raise RuntimeError("run without -O")
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--source",type=Path,default=HERE/".trivial-search")
    p.add_argument("--output",type=Path)
    a=p.parse_args(); out=a.output or a.source;out.mkdir(exist_ok=True,parents=True)
    data=json.loads((HERE/"dead_options_manifest.json").read_text())
    for t in TABLES:rebuild(t,data["tables"][t],a.source,out)
