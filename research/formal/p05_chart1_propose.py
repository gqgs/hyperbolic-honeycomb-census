"""Reproduce one of the two p0_5 chart-1 complementary RUP packets.

The generators use the original 528-chart signed geometry and full proposed
keys. The independent Lean verifier checks all retained geometric hints and
the key coverage directly against Tables.lean.
"""
import argparse
from hashlib import sha256
from pathlib import Path
import subprocess
import sys
import tempfile

from p05_chart1_reduction import HERE

CASES={
    "pilot":((1,347,351,51,419),"461427cd32237dcec8728ff63d1e5e0717eebc0cd22ad5bcc538f30b0862e240"),
    "side":((1,347,351,51),"fc8c0ae77c5b1b5acc54a5da94e00f33de6c3deb740310d39e275291cecf02de"),
}


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("case",choices=CASES)
    p.add_argument("output",type=Path)
    p.add_argument("--input",type=Path,default=HERE/".trivial-search")
    p.add_argument("--solver",type=Path,default=HERE.parent/"lean-4.24.0-linux/bin/cadical")
    a=p.parse_args();seed,expected=CASES[a.case];inputs=a.input.resolve()
    with tempfile.TemporaryDirectory(prefix="p05-chart1-") as d:
        temp=Path(d);goals=temp/"goals"
        goals.write_text(" ".join(map(str,seed))+"\n")
        subprocess.run([sys.executable,"-B",str(HERE/"p05_c3_cadical.py"),str(goals),str(temp),
                        "--folder",str(inputs),"--masks",str(inputs/"p0_5.masks"),
                        "--solver",str(a.solver.resolve())],check=True,cwd=HERE)
        target=temp/"packet.json.xz"
        trace=temp/("x".join(map(str,seed))+".trace")
        subprocess.run([sys.executable,"-B",str(HERE/"p05_c3_minrup.py"),str(target),
                        str(trace),"--input",str(inputs)],check=True,cwd=HERE)
        raw=target.read_bytes()
        digest=sha256(raw).hexdigest()
        if digest!=expected: raise ValueError(f"packet differs from the pinned run: {digest}")
        a.output.write_bytes(raw)
    print(digest,a.output,flush=True)


if __name__=="__main__": main()
