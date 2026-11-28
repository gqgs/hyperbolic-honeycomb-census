"""Replay the bounded p1_4 direct-tree checkpoint with one Lean worker.

Upstream directories must provide the validated p1_4 selector problem,
TrivialPositiveP14N29160Positive, P14RootZero, and AnchorCount (chart 342).
The optional --original-packet pilot also requires P14UpperOriginal16384.
"""
import argparse
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys
from archive_positive import compile_modules

HERE=Path(__file__).resolve().parent
SAMPLE=[3,411,275,289,75,99,87,341,298]

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work",type=Path,required=True)
    parser.add_argument("--dependency",type=Path,action="append",required=True)
    parser.add_argument("--original-packet",type=Path)
    parser.add_argument("--resume",action="store_true")
    parser.add_argument("--join-only",action="store_true")
    a=parser.parse_args()
    work=a.work.resolve();work.mkdir(exist_ok=True,parents=True)
    deps=[f.resolve() for f in a.dependency]
    base=[sys.executable,"-B",str(HERE/"p14_direct_subtrees.py"),"--work",str(work),"--run"]
    for d in deps: base+=["--dependency",str(d)]
    if a.resume: base+=["--resume"]
    roots=["P14DirectQuantities.chart234","P14DirectQuantities.subtree64","P14DirectQuantities.full_after_two",
           "P14DirectSlices.original","P14DirectSlices.upper_of_children"]
    if not a.join_only:
        subprocess.run([*base,"--path","3","411","275"],cwd=HERE,check=True)
        subprocess.run([*base,"--condition","234","--reorder"],cwd=HERE,check=True)
    mods=["P14DirectControls","trivial_search_branch_lower","OriginalBranchCounts","P14DirectSlices","P14DirectQuantities","P14DirectResidualRow","P14DirectResidue"]
    if a.original_packet:
        if not a.join_only:
            subprocess.run([*base,"--path",*map(str,SAMPLE),"--original-packet",str(a.original_packet.resolve()),
                            "--original-prefix","16384"],cwd=HERE,check=True)
        sample="P14Direct"+"x".join(map(str,SAMPLE))+"Src16384"
        roots.append(sample+".upper")
    expected=["Census."+n for n in roots]
    imports=["P14DirectResidue","P14DirectSlices","P14DirectControls"]
    if a.original_packet: imports.append(sample)
    trust=work/"P14DirectSourceTrust.lean"
    source="\n".join([*("import "+m for m in imports),*("#print axioms "+m for m in expected),""])
    if not trust.is_file() or trust.read_text()!=source: trust.write_text(source)
    # The terminal imports the previously certified positive families without
    # running any of their acceptance computations a second time.
    compile_modules(work,HERE,mods,deps,1040000,a.resume)
    audit="from pathlib import Path as P; import sys; from archive_positive import compile_modules; compile_modules(P(sys.argv[1]),P.cwd(),['P14DirectSourceTrust'],[P(x) for x in sys.argv[2:]],1040000,False)"
    done=subprocess.run([sys.executable,"-B","-c",audit,str(work),*map(str,deps)],cwd=HERE,
                        text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    print(done.stdout,end="",flush=True)
    done.check_returncode()
    allowed={"propext","Classical.choice","Quot.sound"}
    for name in expected:
        m=re.search(r"'"+re.escape(name)+r"' depends on axioms: \[([^\]]*)\]",done.stdout)
        if not m or set(t.strip() for t in m[1].split(","))-allowed:
            raise RuntimeError("unverified transitive axiom report for "+name)
    child=["archive_positive.py","p14_direct_anchor.py","p14_direct_subtrees.py","p14_direct_checkpoint.py",
           "DirectTreeUpper.lean","P14DirectControls.lean","P14DirectSlices.lean","P14DirectQuantities.lean","P14DirectResidualRow.lean","P14DirectResidue.lean",
           "direct_upper_p1_4.bin.xz","p05_upper_hints.cpp","trivial_search.cpp","p05_upper_python.py",
           "p05_upper_rows.py","three_cap_positive.py","trivial_search.py","direct_upper_tables.py",
           "Tables.lean","lean-toolchain","DirectGeometryRules.lean","DirectGeometryCount.lean","BitRupLanes.lean","OriginalBranchCounts.lean",
           "trivial_search_branch_lower.lean"]
    if a.original_packet: child+=["DirectTreeSource.lean","p25_original.py","trivial_search_upper.sha256"]
    files={f"formal/{n}":HERE/n for n in child}
    for glob in ["P14Direct3x411x275*.lean","P14Direct234*.lean","P14DirectSourceTrust.lean"]:
        for f in work.glob(glob):
            if "Src" in f.name and not a.original_packet: continue
            files["generated/"+f.name]=f
    output=[]
    for name,path in sorted(files.items()):
        content=path.read_bytes()
        if name.endswith(".lean") and re.search(rb"\b(?:sorry|admit|axiom|native_decide|sorryAx|ofReduceBool|trustCompiler)\b",content):
            raise RuntimeError("unexpected proof mechanism in "+name)
        target=work/"sources"/name
        target.parent.mkdir(parents=True,exist_ok=True)
        if not target.is_file() or target.read_bytes()!=content: target.write_bytes(content)
        output.append(sha256(content).hexdigest()+"  "+name+"\n")
    manifest="".join(output)
    (work/"direct-sources.sha256").write_text(manifest)
    print(len(files),"sources/inputs; SHA-256",sha256(manifest.encode()).hexdigest(),flush=True)

if __name__=="__main__": main()
