"""Verify chart 408 is impossible in p1_4, and check the eleven-child unrestricted reduction."""
import argparse
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys

from archive_positive import compile_modules


HERE=Path(__file__).resolve().parent
CORE_SHA="d7fbe45433188c443647b86e48e3a0dacd6c47f15d52388d5f6ed6693b21f49f"
NAMES=["Census.P14DirectImpossible408S32768.impossible",
       *("Census.P14DirectColumn."+n for n in ("chart408","column408","full_after_column","upper_of_eleven","last_row_support"))]


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--work",type=Path,required=True)
    p.add_argument("--original-packet",type=Path,required=True)
    p.add_argument("--dependency",type=Path,action="append",required=True)
    p.add_argument("--resume",action="store_true")
    a=p.parse_args()
    work=a.work.resolve();work.mkdir(exist_ok=True,parents=True)
    deps=[d.resolve() for d in a.dependency]
    packet=HERE/"p14_direct_zero408.json.xz"
    if sha256(packet.read_bytes()).hexdigest()!=CORE_SHA:
        raise ValueError("unexpected chart-408 refutation digest")
    opts=[v for d in deps for v in ("--dependency",str(d))]
    args=[sys.executable,"-B",str(HERE/"p14_direct_zeros.py"),"--packet",str(packet),"--work",str(work),
          "--original-packet",str(a.original_packet.resolve()),"--original-prefix","32768","--run",*opts]
    if a.resume: args.append("--resume")
    subprocess.run(args,cwd=HERE,check=True)
    compile_modules(work,HERE,["P14DirectColumn"],deps,970000,a.resume)
    source="\n".join(["import P14DirectColumn",*("#print axioms "+n for n in NAMES),""])
    audit=work/"P14DirectColumnTrust.lean"
    audit.write_text(source)
    code=("from archive_positive import compile_modules;from pathlib import Path as P;import sys;"
          "compile_modules(P(sys.argv[1]),P.cwd(),['P14DirectColumnTrust'],[P(s) for s in sys.argv[2:]],970000,False)")
    done=subprocess.run([sys.executable,"-B","-c",code,str(work),*map(str,deps)],cwd=HERE,
                        check=True,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    print(done.stdout,end="")
    for name in NAMES:
        m=re.search(r"'"+re.escape(name)+r"' depends on axioms: \[([^\]]*)\]",done.stdout)
        if not m or set(x.strip() for x in m[1].split(","))-{"propext","Quot.sound","Classical.choice"}:
            raise RuntimeError("unverified transitive axiom report for "+name)
    names=["DirectSeedRup.lean","P14DirectColumn.lean","p14_direct_zeros.py","p14_direct_zero_probe.py",
           "p14_direct_zero408.json.xz","p14_direct_column_release.py","p14_direct_subtrees.py",
           "p25_original.py","p25_original_check.py","BitRupSparse.lean","BitRupLanes.lean",
           "DeadOptionsP14.lean","DeadOptionsRup.lean","dead_options.py","bit_rup_slice.py",
           "P14DirectPairFinal.lean","archive_positive.py","trivial_search_upper.sha256","lean-toolchain"]
    files={"formal/"+n:HERE/n for n in names}
    files["upstream/p1_4.inputs.xz"]=a.original_packet/"p1_4.inputs.xz"
    targets=(work/"p14-zero-modules.txt").read_text().splitlines()
    for f in [*(work/(m+".lean") for m in targets),audit]:
        files["generated/"+f.name]=f
    rows=[]
    for name,f in sorted(files.items()):
        data=f.read_bytes()
        # Exclude prose such as “powers admit primitive kernel reduction.” The
        # terminal axiom reports above audit the elaborated declarations.
        declarations=re.sub(rb"/-.*?-/|--[^\n]*",b" ",data,flags=re.S) if name.endswith(".lean") else b""
        if re.search(rb"\b(?:sorry|admit|axiom|native_decide|sorryAx|ofReduceBool|trustCompiler)\b",declarations):
            raise RuntimeError("unexpected proof mechanism: "+name)
        rows.append(sha256(data).hexdigest()+"  "+name+"\n")
    manifest="".join(rows).encode()
    (work/"p14-column-sources.sha256").write_bytes(manifest)
    print(len(rows),"inputs/sources, manifest SHA-256",sha256(manifest).hexdigest(),flush=True)


if __name__=="__main__":main()
