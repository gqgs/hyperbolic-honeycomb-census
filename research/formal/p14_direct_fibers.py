"""Regenerate and kernel-check the three smallest original adjacent-cap row certificates."""
import argparse
from hashlib import sha256
from pathlib import Path

from archive_positive import compile_modules
from p14_direct_anchor import proof
from p14_direct_subtrees import generate,scan,visit
from p25_sparse_final import BASE

HERE=Path(__file__).resolve().parent
CACHE=[".direct-upper-leaves/three409",".upper-original-14",".bit-rup-work/lane/source-clean/olean",
       ".trivial-search",".trivial-prefix",".bit-rup-work",".finite-positive",".checked",".one-release",*BASE]
FIBERS={(2,413):(16,12),(3,410):(376,28),(2,411):(496,28)}


def emit(work,packet,pair):
    work.mkdir(exist_ok=True,parents=True)
    data,rows,tree=scan()
    branch=visit(tree,pair)
    n,step=FIBERS[pair]
    if branch[2]!=n:raise ValueError("pinned tape quota mismatch")
    i,j=pair
    doc=proof(data[branch[0]:branch[1]],(1<<i)|(1<<j))
    mods=generate(work,list(pair),doc,rows,n,step,packet,67557)
    order=["BitRupLanes","DirectGeometryRules","DirectGeometryCount","DirectTreeUpper","DirectTreeSource",*mods]
    text="".join(f"{sha256((work/(m+'.lean')).read_bytes()).hexdigest()}  {m}.lean\n" for m in sorted(mods))
    (work/"direct-fiber.sha256").write_text(text)
    print(f"{i},{j}: {len(mods)} generated sources, {len(doc['nodes'])} nodes, {len(doc['facts'])} rules, manifest {sha256(text.encode()).hexdigest()}",flush=True)
    return order


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("work",type=Path);p.add_argument("original_packet",type=Path)
    p.add_argument("first",type=int);p.add_argument("last",type=int)
    p.add_argument("--build",action="store_true")
    p.add_argument("--resume",action="store_true")
    p.add_argument("--dependency",type=Path,action="append",default=[])
    p.add_argument("--rss-kib",type=int,default=1450000)
    a=p.parse_args();work=a.work.resolve();pair=(a.first,a.last)
    if pair not in FIBERS or work==HERE or HERE.is_relative_to(work) or a.rss_kib<1:
        p.error("unsupported fiber, output directory or resource limit")
    mods=emit(work,a.original_packet.resolve(),pair)
    if a.build:
        deps=[*a.dependency,*(HERE/d for d in CACHE)]
        compile_modules(work,HERE,mods,[d.resolve() for d in deps],a.rss_kib,a.resume)
        # Recompile the short terminal even when all numeric pages are reused.
        compile_modules(work,HERE,[mods[-1]],[d.resolve() for d in deps],a.rss_kib,False)

if __name__=="__main__":main()
