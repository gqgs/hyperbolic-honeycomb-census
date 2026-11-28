"""Replay the fixed-metric witnesses or regenerate the complete census."""
import argparse
import hashlib
import lzma
import os
from pathlib import Path
import re
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT))
from audit_geometry import CAPSETS, Geometry, Problem, subgroups

DIGESTS = (
    "064deb808fe8e1918b389451149254701aade10e3d905f77f6cce1ea07e63af4",
    "9c2d85855beda38ce121a87d635a9932a8e41450a65ce3950cee0d341dcd66ba",
    "72ac16254727bf97606e77915cc8d682ebf45e3e37ce6837cfcb2596ed350d86",
    "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
    "7c3a7ff522922b08aa67dcce0ff9c05e1d8b046194c9fda3cd909f3727b45378",
    "382598da988a228a874e82d983d1c89a83aa51215a2869fcae50166bf359f18d",
)
CLASS_COUNTS = (3053,3744,3443,0,1,1)
CHIRAL_COUNTS = (104,144,122,0,0,0)


def check_record(problem, choices):
    n = len(problem.reps)
    if sorted(set(choices)) != choices or any(i < 0 or i >= len(problem.options) for i in choices):
        raise ValueError("invalid side-option IDs")
    end = [-1] * n
    for i in choices:
        for x,y in problem.options[i]:
            if end[x] != -1:
                raise ValueError("side coverage overlaps")
            end[x] = y
    assert all(0 <= y < n for y in end)
    for x,y in enumerate(end):
        assert end[y] == x and problem.tag[x] == problem.tag[y]
        assert end[problem.s2[x]] == problem.s2[y] and end[problem.s3[x]] == problem.s3[y]
        z = x
        for _ in range(problem.p[x]):
            z = problem.s1[end[z]]
        assert z == x
    return struct.pack("<"+"H"*n, *end)


def unpack(directory):
    data = lzma.decompress((HERE/"witnesses.txt.xz").read_bytes())
    assert hashlib.sha256(data).hexdigest()=="2b045a757e33ba747338136fc6e757aeedee83e9b1544bf6ca5ac7ab47226592"
    rows = [tuple(map(int,l.split())) for l in data.splitlines()]
    assert rows == sorted(set(rows)) and len(rows)==sum(CLASS_COUNTS)
    used = 0
    for c, caps in enumerate(CAPSETS):
        geo = Geometry(caps)
        groups = subgroups(geo.group) if c<4 else [frozenset(geo.group)]
        for i,h in enumerate(groups):
            p=Problem(geo,h)
            with (directory/f"audit-models-{c}-{i}.bin").open("wb") as out:
                for a,b,*choices in rows:
                    if (a,b)==(c,i):
                        out.write(check_record(p,choices))
                        used+=1
    assert used == len(rows)


def run(args):
    subprocess.run(args,cwd=ROOT,check=True)


def verify_case(case, out, minimizer, full):
    cmd=[sys.executable,"-B","audit_compare.py",str(case),str(out),str(minimizer)]
    if full: cmd.append("--enumerate")
    with (out/f"compare-{case}.log").open("w") as log:
        subprocess.run(cmd,cwd=ROOT,stdout=log,check=True)
    report=(out/f"compare-{case}.log").read_text()
    rows=re.findall(r"^order (\d+) classes (\d+) chiral (\d+)$",report,re.M)
    assert sum(int(x) for _,x,_ in rows)==CLASS_COUNTS[case]
    assert sum(int(x) for _,_,x in rows)==CHIRAL_COUNTS[case]
    with (out/f"audit-classes-{case}.bin").open("rb") as f:
        assert hashlib.file_digest(f,"sha256").hexdigest()==DIGESTS[case]
    print(f"case {case}: {CLASS_COUNTS[case]} classes, {CHIRAL_COUNTS[case]} chiral; digest verified",flush=True)


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("mode",choices=["quick","full"])
    ap.add_argument("--checker",type=Path,help="path to DRAT-trim for full mode")
    ap.add_argument("--output",type=Path,help="parent for a newly allocated run directory")
    a=ap.parse_args()
    if a.mode=="full" and not a.checker:
        ap.error("full mode requires --checker pointing to DRAT-trim")
    full=a.mode=="full"
    out=Path(tempfile.mkdtemp(prefix="waterman-census-",dir=a.output)).resolve()
    print("Run directory",out,flush=True)
    run([sys.executable,"-B","audit_model_solids.py"])
    run([sys.executable,"-B","audit_spherical_stars.py"])
    exe=out/"minimizer"
    run([os.environ.get("CXX","c++"),"-std=c++17","-O2","audit_flag_language.cpp","-o",str(exe)])
    unpack(out)
    for c in range(6): verify_case(c,out,exe,False)
    if full:
        checked=out/"independent"
        checked.mkdir()
        checker=a.checker.resolve()
        run([sys.executable,"-B","audit_drat.py","0",str(checked),str(checker),"--fixture","census_audit_fixture.json"])
        for c in range(6):
            verify_case(c,checked,exe,True)
            # Compare certificate bytes directly across the two computations.
            import filecmp
            assert filecmp.cmp(out/f"audit-classes-{c}.bin",checked/f"audit-classes-{c}.bin",shallow=False)
            cmd=[sys.executable,"-B","audit_replay.py",str(c),str(checked)]
            if c==0: cmd.append("--negative-control")
            run(cmd)
            run([sys.executable,"-B","audit_drat.py",str(c),str(checked),str(checker)])
    print("Verified 10,242 witness classes and 370 orientation splittings.",flush=True)


if __name__=="__main__":
    main()
