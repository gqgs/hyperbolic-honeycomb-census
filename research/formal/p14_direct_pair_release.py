"""Replay the full (1,409) selector branch, its image under the chart involution, and the 14-child reduction."""
import argparse
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys

from archive_positive import compile_modules


HERE = Path(__file__).resolve().parent
BRANCH = "P14Direct1x409Src16384"
ROOTS = ["Census.P14DirectTransport.rejectsWrongFlagMap", "Census.P14DirectTransport.cell_swap", "Census.P14DirectTransport.upper_of_fifteen",
         "Census.P14DirectPair409.exact292", "Census.P14DirectPair409.exact292_partner",
         "Census.P14DirectPair409.full_after_pair", "Census.P14DirectPair409.upper_of_fourteen",
         "Census.P14DirectTransport.chart260","Census.P14DirectTransport.chart374"]


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--work", type=Path, required=True)
    p.add_argument("--dependency", type=Path, action="append", required=True)
    p.add_argument("--original-packet", type=Path, required=True)
    p.add_argument("--rss-kib", type=int, default=1015808)
    p.add_argument("--resume", action="store_true")
    a = p.parse_args()
    out = a.work.resolve()
    out.mkdir(exist_ok=True, parents=True)
    deps = [d.resolve() for d in a.dependency]
    options = [v for d in deps for v in ("--dependency", str(d))]
    resume = ["--resume"] if a.resume else []
    for script, flags in [("p14_direct_subtrees.py", ["--path","1","409","--original-prefix","16384",
                              "--original-packet",str(a.original_packet.resolve())]),
                          ("p14_direct_symmetry.py", ["--rss-kib",str(a.rss_kib)])]:
        subprocess.run([sys.executable, "-B", str(HERE / script), "--work", str(out),
                        "--run", *flags, *options, *resume], cwd=HERE, check=True)
    compile_modules(out, HERE, ["P14DirectPair409", "P14DirectPairFinal", "P14DirectPartnerCounts"], deps, a.rss_kib, a.resume)
    source = "\n".join(["import P14DirectPairFinal", "import P14DirectPartnerCounts", "import P14DirectTransportControl", *("#print axioms " + r for r in ROOTS), ""])
    audit = out / "P14DirectPairTrust.lean"
    audit.write_text(source)
    code = ("from pathlib import Path as P;import sys;from archive_positive import compile_modules;"
            "compile_modules(P(sys.argv[1]),P.cwd(),['P14DirectPairTrust'],[P(s) for s in sys.argv[3:]],int(sys.argv[2]),False)")
    cmd = [sys.executable, "-B", "-c", code, str(out), str(a.rss_kib), *map(str, deps)]
    check = subprocess.run(cmd, cwd=HERE, check=True, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(check.stdout, end="")
    permitted = {"propext", "Classical.choice", "Quot.sound"}
    for root in ROOTS:
        m = re.search(r"'" + re.escape(root) + r"' depends on axioms: \[([^\]]*)\]", check.stdout)
        if "'"+root+"' does not depend on any axioms" in check.stdout:
            continue
        if not m or {x.strip() for x in m[1].split(",") if x.strip()} - permitted:
            raise RuntimeError("missing or unexpected transitive axiom report for " + root)
    inputs = ["p14_direct_pair_release.py","p14_direct_symmetry.py","p14_direct_subtrees.py","p14_direct_anchor.py",
              "p05_wide_symmetry.py","endpoint_transport.py","p25_original.py","trivial_search_upper.sha256",
              "EndpointTransportWide.lean","EndpointTransportSeeds.lean",
              "P14DirectSlices.lean","P14DirectReduced.lean","P14DirectPair409.lean","P14DirectPairFinal.lean","P14DirectPartnerCounts.lean",
              "DirectTreeSource.lean","DirectTreeUpper.lean","trivial_search_branch_lower.lean",
              "direct_upper_p1_4.bin.xz","lean-toolchain"]
    paths = {"formal/"+name: HERE/name for name in inputs}
    paths["upstream/p1_4.inputs.xz"] = a.original_packet/"p1_4.inputs.xz"
    for pattern in [BRANCH+"*.lean","P14DirectTransport*.lean","P14DirectPairTrust.lean"]:
        for f in out.glob(pattern):
            paths["generated/"+f.name]=f
    rows=[]
    for n,f in sorted(paths.items()):
        content=f.read_bytes()
        if n.endswith(".lean") and re.search(rb"\b(?:sorry|admit|axiom|native_decide|sorryAx|ofReduceBool|trustCompiler)\b", content):
            raise RuntimeError("unexpected proof mechanism in "+n)
        rows.append(sha256(content).hexdigest()+"  "+n+"\n")
    manifest="".join(rows).encode()
    (out/"p14-pair-sources.sha256").write_bytes(manifest)
    print(len(rows), "inputs and sources; manifest SHA-256", sha256(manifest).hexdigest())


if __name__ == "__main__":
    main()
