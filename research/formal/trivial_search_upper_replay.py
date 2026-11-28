"""Regenerate and independently replay complete externally checked selector upper bounds.

Normal reconstruction starts from the package's Tables.lean. Supply --base to reuse
compact clauses whose universal semantics are still audited by the independent checker.
Use --verify-only to check the packed proof using only the Python standard library.
"""
import argparse
import hashlib
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

from trivial_search import HERE
from trivial_search_check_upper import verify
from trivial_search_trim_upper import trim

MANIFEST=HERE/"trivial_search_upper.sha256"
RESULT={"p1_4":29160,"p2_5":31912}


def run(script,*args):
    subprocess.run([sys.executable,"-B",str(HERE/script),*map(str,args)],cwd=HERE,check=True)


def compare(directory,name):
    files={}
    for line in MANIFEST.read_text().splitlines():
        expected,filename=line.split()
        if filename.startswith(name+"."):
            files[filename]=expected
    if len(files)!=3:
        raise ValueError("incomplete upper certificate manifest")
    for f,expected in files.items():
        actual=hashlib.sha256((directory/f).read_bytes()).hexdigest()
        if actual!=expected:
            raise ValueError(f"wrong digest {f}: {actual}")


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("output",type=Path)
    p.add_argument("tables",nargs="+",choices=sorted(RESULT))
    p.add_argument("--base",type=Path)
    p.add_argument("--verify-only",action="store_true")
    a=p.parse_args()
    out=a.output.resolve()
    if not a.verify_only:
        out.mkdir(parents=True,exist_ok=True)
        with TemporaryDirectory(prefix="trivial-upper-") as temp:
            temp=Path(temp)
            base=a.base.resolve() if a.base else temp/"compact"
            if not a.base:
                run("trivial_search.py",*a.tables,"--output",base)
                for name in a.tables:
                    run("trivial_compact_cnf.py",name,"--directory",base)
            raw=temp/"numeric"
            run("trivial_search_bcp.py","--base",base,"--learn","--lookahead","6","--audit",
                "--dictionary","--proof-dir",raw,*a.tables)
            for name in a.tables:
                trim(name,raw,out)
    for name in a.tables:
        compare(out,name)
        status=verify(name,out)
        if status["upper"]!=RESULT[name]:raise ValueError("unexpected root upper bound")
        print(name,status,flush=True)


if __name__=="__main__":
    main()
