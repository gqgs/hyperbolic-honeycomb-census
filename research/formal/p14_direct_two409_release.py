"""Replay one complete p1_4 zero-count cell and the exact original first/last-row support."""
import argparse
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys

from archive_positive import compile_modules, write


HERE=Path(__file__).resolve().parent
TREE="P14Direct2x409Src32768"
ROOTS=["Census."+TREE+".upper",*("Census.P14DirectTwo409."+name for name in (
    "actual_rows","cell2_409","cell2_412","matrix_support","count_support","full_after_zero_pair","upper_of_ten"))]


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--work",type=Path,required=True)
    p.add_argument("--original-packet",type=Path,required=True)
    p.add_argument("--dependency",type=Path,action="append",required=True)
    p.add_argument("--resume",action="store_true")
    a=p.parse_args()
    out=a.work.resolve()
    out.mkdir(exist_ok=True,parents=True)
    deps=[d.resolve() for d in a.dependency]
    opts=[v for d in deps for v in ("--dependency",str(d))]
    source=a.original_packet.resolve()
    cmd=[sys.executable,"-B",str(HERE/"p14_direct_subtrees.py"),"--path","2","409",
         "--original-prefix","32768","--original-packet",str(source),"--work",str(out),"--run",*opts]
    if a.resume:cmd.append("--resume")
    subprocess.run(cmd,cwd=HERE,check=True)
    compile_modules(out,HERE,["P14DirectTwo409"],deps,970000,a.resume)
    audit=out/"P14DirectTwo409Trust.lean"
    write(audit,"\n".join(["import P14DirectTwo409",*("#print axioms "+name for name in ROOTS),""]))
    code=("from pathlib import Path as P;import sys;from archive_positive import compile_modules;"
          "compile_modules(P(sys.argv[1]),P.cwd(),['P14DirectTwo409Trust'],[P(d) for d in sys.argv[2:]],970000,False)")
    check=subprocess.run([sys.executable,"-B","-c",code,str(out),*map(str,deps)],cwd=HERE,
                         check=True,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    print(check.stdout,end="")
    for name in ROOTS:
        if f"'{name}' does not depend on any axioms" in check.stdout:continue
        m=re.search(r"'"+re.escape(name)+r"' depends on axioms: \[([^\]]*)\]",check.stdout)
        if not m or {x.strip() for x in m[1].split(",") if x.strip()}-{"propext","Quot.sound","Classical.choice"}:
            raise ValueError("unexpected transitive trust for "+name)
    inputs=["P14DirectTwo409.lean","P14DirectColumn.lean","P14DirectPairFinal.lean",
            "P14DirectReduced.lean","P14DirectSlices.lean","p14_direct_two409_release.py",
            "p14_direct_subtrees.py","p14_direct_anchor.py","DirectTreeSource.lean","DirectTreeUpper.lean",
            "DirectGeometryCount.lean","DirectGeometryRules.lean","direct_upper_p1_4.bin.xz",
            "p25_original.py","archive_positive.py","trivial_search_upper.sha256","lean-toolchain"]
    paths={"formal/"+n:HERE/n for n in inputs}
    paths["upstream/p1_4.inputs.xz"]=source/"p1_4.inputs.xz"
    # Use this release's immutable prefix; an unrelated cell cannot enter its manifest.
    for f in [*out.glob(TREE+"*.lean"),audit]:paths["generated/"+f.name]=f
    rows=[]
    for n,f in sorted(paths.items()):
        content=f.read_bytes()
        if n.endswith(".lean"):
            declarations=re.sub(rb"/-.*?-/|--[^\n]*",b" ",content,flags=re.S)
            if re.search(rb"\b(?:sorry|admit|axiom|native_decide|sorryAx|ofReduceBool|trustCompiler)\b",declarations):
                raise ValueError("unexpected proof mechanism in "+n)
        rows.append(sha256(content).hexdigest()+"  "+n+"\n")
    manifest="".join(rows).encode()
    (out/"p14-two409-sources.sha256").write_bytes(manifest)
    print(len(rows),"inputs/sources; SHA-256",sha256(manifest).hexdigest(),flush=True)


if __name__=="__main__":main()
