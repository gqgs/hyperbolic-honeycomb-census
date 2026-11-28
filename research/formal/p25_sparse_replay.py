"""Prepare or replay the private sparse p2_5 arithmetic and its actual chart action."""
from pathlib import Path
import argparse
import os

from p25_cap_topology import generate as cap_topology
from trivial_search_global_subtree import generate as canonical_tree
from p25_seed_symmetry import emit
from p25_sparse_forest import generate, ROOT
from trivial_search_global_dag import run

CORE=["P25SparseCut","P25SparseBase","P25SparseZero"]
GRAFT=["P25SparseGraftBounds","P25SparseGrafts"]


def prepare(out,forest):
    emit(out)
    generate(forest,out)
    canonical_tree(forest,51844,out,8,8,785,True,28)
    cap_topology(out,out,forest)
    for m in [*CORE,*GRAFT,"P25SeedClosed","P25CutTopology"]:
        (out/(m+".lean")).write_bytes((ROOT/(m+".lean")).read_bytes())
    def plan(name,modules):
        (out/name).write_text("\n".join(modules)+"\n")
    (out/"P25Original24863.lean").write_text("\n".join([
        "import P25Bound24863","import P25TermsP0078Result","import P25UpperOriginal",
        "namespace Census.TrivialForest.P25Canonical51844K8Slim","open TrivialMask",
        "theorem unconditional24863 : count p2_5 (mask D24863) ≤ 16880 :=",
        "  scoped24863 (fun ids sol => P25Terms.P0078.consequence (mask ids).testBit (P25UpperChunks.original_valid ids sol))",
        "#print axioms unconditional24863","end Census.TrivialForest.P25Canonical51844K8Slim",""]))
    plan("P25Sparse.base",CORE)
    plan("P25Sparse.topologyBase",["P25CutTopology"])
    plan("P25Sparse.closed",["P25SeedClosed"])
    plan("P25Sparse.graftBounds",GRAFT[:1])
    plan("P25Sparse.grafts",[*GRAFT[1:],"P25Original24863"])
    plan("P25Sparse.logic",[m for m in (out/"P25Sparse.modules").read_text().splitlines() if not m.endswith("Checks")])


def verify(lean,out,prebuilt,stage,jobs):
    paths=[*prebuilt,*(Path(p) for p in os.environ.get("LEAN_PATH","").split(os.pathsep) if p)]
    parts={
        "symmetry":[("P25Seed.modules",1024),("P25Sparse.closed",2048)],
        "base":[("P25Sparse.base",1024)],
        "canonical":[("P25Canonical51844K8Slim.modules",1024)],
        "topology":[("P25Sparse.topologyBase",1024),("P25Cap.modules",1024)],
        "numeric":[("P25Sparse.numeric",1024)],
        "logic":[("P25Sparse.logic",1024)],
        "grafts":[("P25Sparse.graftBounds",1024),("P25Sparse.grafts",2048)],
    }
    chosen=parts if stage=="all" else [stage]
    for key in chosen:
        for plan,limit in parts[key]:
            run(lean,out/plan,out/"olean",paths,590 if key=="canonical" else 10**7,1 if limit>1024 else jobs,700*1024,ceiling=limit*1024)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    sub=p.add_subparsers(dest="action",required=True)
    prep=sub.add_parser("prepare");prep.add_argument("out",type=Path)
    prep.add_argument("--forest",type=Path,default=ROOT/"p25_forest.xz")
    chk=sub.add_parser("verify");chk.add_argument("lean",type=Path);chk.add_argument("out",type=Path)
    chk.add_argument("--prebuilt",type=Path,action="append",default=[])
    chk.add_argument("--stage",choices=["symmetry","base","canonical","topology","numeric","logic","grafts","all"],default="all")
    chk.add_argument("--jobs",type=int,choices=[1,2],default=1)
    args=p.parse_args()
    if args.action=="prepare":prepare(args.out,args.forest)
    else:verify(args.lean,args.out,args.prebuilt,args.stage,args.jobs)
