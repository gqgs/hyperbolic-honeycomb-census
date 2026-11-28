"""Standalone table decoder and replay driver for the one-cap upper certificate."""
import argparse
from hashlib import sha256
import json
import lzma
from pathlib import Path
import os
import subprocess
from tempfile import TemporaryDirectory
from time import monotonic
from three_cap_positive import table_data,lane

HERE=Path(__file__).resolve().parent
PACKET=HERE/"p05_upper_rows.bin.xz"


def actual_table(name="p0_5"):
    n,s1,_,_,_,orders,rows,options=table_data(name)
    yield [n,len(rows),len(options)]
    yield [lane(orders,x) for x in range(n)]
    for row in rows:yield [len(row),*row]
    for domain,word in options:
        steps=[(x,lane(s1,lane(word,x))) for x in range(n) if domain>>x&1]
        yield [len(steps),*(z for pair in steps for z in pair)]


def raw(rows):
    return "".join(" ".join(map(str,row))+"\n" for row in rows).encode()


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--regenerate",action="store_true",help="replace hints using the independent native search")
    p.add_argument("--work",type=Path)
    a=p.parse_args()
    with TemporaryDirectory(prefix="p05-geometry-") as temp:
        work=a.work.resolve() if a.work else Path(temp)
        work.mkdir(exist_ok=True,parents=True)
        cxx=os.environ.get("CXX","c++")
        source=(HERE/"p05_upper_check.cpp")
        v=work/"check";tree=work/"hints.bin"
        if a.regenerate:
            from trivial_search import decoded
            h=work/"generate"
            subprocess.run([cxx,"-O3","-std=c++17",str(HERE/"p05_upper_hints.cpp"),"-o",str(h)],check=True)
            subprocess.run([str(h),str(tree)],input=raw(decoded("p0_5")),check=True)
        else:
            tree.write_bytes(lzma.decompress(PACKET.read_bytes()))
        subprocess.run([cxx,"-O3","-std=c++17","-Wall","-Wextra",str(source),"-o",str(v)],check=True)
        t=monotonic()
        result=subprocess.run([str(v),str(tree)],input=raw(actual_table()),stdout=subprocess.PIPE,check=True)
        print(result.stdout.decode().strip(),f"in {monotonic()-t:.2f}s",flush=True)
        if a.regenerate:
            packed=lzma.compress(tree.read_bytes(),preset=6)
            PACKET.write_bytes(packed)
            print(PACKET.name,len(packed),sha256(packed).hexdigest(),flush=True)


if __name__=="__main__":main()
