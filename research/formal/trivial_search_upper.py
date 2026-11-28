"""Measure exact upper bounds using arithmetic row products and residual exact covers.

The listed masks only guide the location of pruning and check the finished number.
The actual upper counts at the accepted terminal nodes are calculated afresh using
surviving row options. This experiment is a native calculation.
"""
from argparse import ArgumentParser
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from time import monotonic

from trivial_search import HERE, NAMES, decoded
from three_cap_positive import table_data


def run(name, base, program, budget, strong, sample):
    masks = [int(s) for s in (base / (name + ".masks")).read_text().splitlines()]
    if masks != sorted(set(masks)):
        raise ValueError("expected distinct ascending candidate masks")
    rows = table_data(name)[-2]
    bits = [sum(1 << i for i in row) for row in rows]
    with TemporaryDirectory(prefix="coxeter-rows-") as directory:
        source = Path(directory) / "rows"
        with source.open("w") as f:
            for chunk in decoded(name):
                print(*chunk, file=f)
            print(len(masks), file=f)
            for mask in masks:
                hits = [axis & mask for axis in bits]
                if any(h.bit_count()!=1 for h in hits):
                    raise ValueError("guide mask has wrong row incidence")
                print(*(h.bit_length()-1 for h in hits),file=f)
        with source.open() as f:
            before=monotonic()
            proc=subprocess.run([program, str(budget), str(int(strong)), str(int(sample))],stdin=f,check=True,text=True,stdout=subprocess.PIPE)
            print(name, "budget",budget,proc.stdout.strip(),f"{monotonic()-before:.2f}s",flush=True)


if __name__=="__main__":
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("tables",choices=NAMES,nargs="+")
    parser.add_argument("--sample",action="store_true",help="print increasingly large explicit product witnesses")
    parser.add_argument("--strong",action="store_true",help="test seed-conditional chart implications")
    parser.add_argument("--budget",type=int,default=128)
    parser.add_argument("--base",type=Path,default=HERE/".trivial-search")
    args=parser.parse_args()
    with TemporaryDirectory(prefix="coxeter-upper-") as work:
        program=Path(work)/"upper"
        subprocess.run([os.environ.get("CXX","c++"),"-std=c++17","-O3","-Wall","-Wextra",
                        str(HERE/"trivial_search_upper.cpp"),"-o",str(program)],check=True)
        for name in args.tables:
            run(name,args.base,program,args.budget,args.strong,args.sample)
