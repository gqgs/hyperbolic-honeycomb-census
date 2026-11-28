"""Optional recomputation of the frequency-ranked geometric core experiment.

Uses the complete stored row tree and the flag table, with no positive
markings or SAT input. The Lean proof checker does not need this profiling run.
The two frequency files take about 60 MB of temporary disk.
"""
import argparse
import lzma
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from p05_upper_rows import HERE,PACKET,raw,actual_table
from p05_upper_hotcores import read,KNOWN,encode
from p05_upper_sample import geometry,close


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--work",type=Path)
    a=p.parse_args()
    with TemporaryDirectory(prefix="p05-support-") as tmp:
        work=a.work.resolve() if a.work else Path(tmp)
        work.mkdir(exist_ok=True,parents=True)
        for src in ["p05_upper_cache","p05_upper_subsume"]:
            subprocess.run([os.environ.get("CXX","c++"),"-O3","-std=c++17",str(HERE/(src+".cpp")),
                            "-o",str(work/src)],check=True)
        tree=work/"root.bin";full=work/"nogoods.txt";minimum=work/"minimal.txt"
        tree.write_bytes(lzma.decompress(PACKET.read_bytes()))
        subprocess.run([str(work/"p05_upper_cache"),str(tree),str(full)],input=raw(actual_table()),check=True)
        subprocess.run([str(work/"p05_upper_subsume"),str(full),str(minimum)],check=True)
        from itertools import islice
        g=geometry()
        with minimum.open() as src:
            selected=[]
            for line in islice(src,100):
                freq,*q=map(int,line.split())
                if close(encode(q),g)[2] or len(q)==1 and q[0] in KNOWN:selected.append(q)
        if selected!=read():raise ValueError("reconstructed core family differs")
        print("the 90 independently checkable selected cores match",flush=True)


if __name__=="__main__":main()
