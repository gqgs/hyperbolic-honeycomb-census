"""Prepare or replay the private p2_5 absolute-dictionary forest checkpoint."""
import argparse
import os
from pathlib import Path
import shutil

from trivial_search_global_dag import run
from trivial_search_global_scope import generate as scope
from trivial_search_global_slim import emit as slim
from trivial_search_global_subtree import generate as subtree

HERE=Path(__file__).resolve().parent
PREFIX="P25Canonical51844K8Slim"
STATIC=["trivial_search_forest_global_sample","trivial_search_global_cut","trivial_search_global_schema",
        "trivial_search_global_range","trivial_search_global_lanes","trivial_search_global_scoped",
        "trivial_search_global_original_results","trivial_search_global_unconditional32",
        "trivial_search_global_bound80","trivial_search_global_unconditional80",
        "trivial_search_global_transport","trivial_search_global_prefix"]


def prepare(forest,raw,out):
    out.mkdir(parents=True,exist_ok=True)
    for m in STATIC:shutil.copyfile(HERE/(m+".lean"),out/(m+".lean"))
    archive=HERE/"p25_forest.xz"
    subtree(archive,11,out)
    subtree(archive,23990,out,8,6)
    subtree(archive,51844,out,8,8,785,True,28)
    slim(raw,out)
    scope(forest,out)
    def listing(n):return (out/n).read_text().splitlines()
    numeric=["trivial_search_forest_global_sample","trivial_search_global_cut","trivial_search_global_schema",
             "trivial_search_global_lanes","trivial_search_global_range","P25BoundNode11",
             *listing("P25Canonical23990K8.modules"),*listing("P25ForestSlim.data"),
             *listing("P25ForestSlim.proofs"),*listing("P25ForestPacked.modules"),"P25ForestPrefixMask",
             "trivial_search_global_scoped",*listing(PREFIX+".modules")[:4],
             "trivial_search_global_bound80","trivial_search_global_transport","trivial_search_global_prefix"]
    symbolic=["trivial_search_global_original_results","trivial_search_global_unconditional32",
              "trivial_search_global_unconditional80"]
    (out/"P25Scope.numeric").write_text("\n".join(numeric)+"\n")
    (out/"P25Scope.symbolic").write_text("\n".join(symbolic)+"\n")
    # Generate the requested next theorem as a build target; its status is the
    # outcome of the region replay, not the presence of these source files.
    (out/"P25Bound24863.lean").write_text(
        f"import {PREFIX}Part0590\nimport trivial_search_global_scoped\n"
        +f"namespace Census.TrivialForest.{PREFIX}\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n"
        +"theorem scoped24863 (h : TrivialUpperTree.Universal p2_5 (P25SharedRup.table P25SharedRup.P0078.code) 135856) :\n"
        +"    TrivialMask.count p2_5 (TrivialMask.mask D24863) ≤ 16880 :=\n"
        +"  P25Scoped.bound D24863 shape24863 (by decide +kernel) ok24863 h\n#print axioms scoped24863\n"
        +f"end Census.TrivialForest.{PREFIX}\n")
    (out/"P25Original24863.lean").write_text(
        "import P25Bound24863\nimport P25TermsP0078Result\nimport P25UpperOriginal\n"
        +f"namespace Census.TrivialForest.{PREFIX}\nopen TrivialMask\n"
        +"theorem unconditional24863 : count p2_5 (mask D24863) ≤ 16880 :=\n"
        +"  scoped24863 (fun ids sol => P25Terms.P0078.consequence (mask ids).testBit (P25UpperChunks.original_valid ids sol))\n"
        +"#print axioms unconditional24863\n"+f"end Census.TrivialForest.{PREFIX}\n")
    (out/"P25Scope.target-numeric").write_text("P25Bound24863\n")
    (out/"P25Scope.target-symbolic").write_text("P25Original24863\n")
    print(f"Prepared {len(numeric)} numeric/data modules, three unconditional sample links and the 1132-module full regional plan.")


def verify(lean,out,paths,stage,jobs):
    paths=[out/"olean",*paths,*(Path(d) for d in os.environ.get("LEAN_PATH","").split(os.pathsep) if d)]
    paths=list(dict.fromkeys(p.resolve() for p in paths))
    def check(plan,jobs,mb,through=10**6):
        run(lean,out/plan,out/"olean",paths,through,jobs,700*1024,ceiling=mb*1024)
    check("P25Scope.numeric",jobs,1024)
    if stage=="sample":
        check("P25Scope.symbolic",1,2048)
    else:
        check(PREFIX+".modules",jobs,1024,590 if stage=="target" else 1131)
        if stage=="target":
            check("P25Scope.target-numeric",1,1024)
            check("P25Scope.target-symbolic",1,2048)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    cmd=p.add_subparsers(dest="mode",required=True)
    prep=cmd.add_parser("prepare")
    prep.add_argument("forest",type=Path,help="generated directory containing P25ForestWords.lean")
    prep.add_argument("bank",type=Path,help="generated canonical P25SharedPxxxxData.lean source directory")
    prep.add_argument("output",type=Path)
    check=cmd.add_parser("verify")
    check.add_argument("lean",type=Path);check.add_argument("output",type=Path)
    check.add_argument("--prebuilt",action="append",type=Path,default=[])
    check.add_argument("--stage",choices=["sample","target","full"],default="sample")
    check.add_argument("--jobs",type=int,choices=[1,2],default=1)
    a=p.parse_args()
    if a.mode=="prepare":prepare(a.forest,a.bank,a.output)
    else:verify(a.lean,a.output,a.prebuilt,a.stage,a.jobs)
