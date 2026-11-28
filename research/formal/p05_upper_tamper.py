"""Negative controls for the p0_5 geometric tree; no mutation touches the stored packet."""
from pathlib import Path
from tempfile import TemporaryDirectory
import lzma
import os
import subprocess
from p05_upper_rows import HERE,PACKET,actual_table,raw
from p05_upper_python import verify
from three_cap_positive import table_data


def main():
    data=lzma.decompress(PACKET.read_bytes());rows=table_data("p0_5")[-2]
    def skip(at):
        r=data[at];at+=1
        if r==len(rows):return at
        n=(len(rows[r])+7)//8;mask=int.from_bytes(data[at:at+n],"little");at+=n
        for _ in range(mask.bit_count()):at=skip(at)
        return at
    if data[:2]!=bytes([0,63]):raise ValueError("changed root split")
    left=skip(2);right=skip(left)
    tests=[
        ("omitted satisfiable root branch", bytes([0,61])+data[2:left]+data[right:], "omitted branch"),
        ("false advertised terminal", data[:left]+bytes([30])+data[right:], "terminal"),
        ("bitmap outside actual row", bytes([0,127])+data[2:], "bitmap"),
        ("terminal at empty seed", bytes([30]), "terminal"),
    ]
    with TemporaryDirectory(prefix="p05-negative-") as tmp:
        tmp=Path(tmp);exe=tmp/"check";packet=tmp/"corrupt.bin"
        subprocess.run([os.environ.get("CXX","c++"),"-O3","-std=c++17",str(HERE/"p05_upper_check.cpp"),"-o",str(exe)],check=True)
        encoded=raw(actual_table())
        for label,changed,expected in tests:
            try:verify(changed)
            except ValueError as e:
                if expected not in str(e):raise
            else:raise ValueError("Python accepted "+label)
            packet.write_bytes(changed)
            native=subprocess.run([str(exe),str(packet)],input=encoded,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
            native_reason="out-of-range branch hint" if expected=="bitmap" else expected
            if native.returncode!=1 or native_reason not in native.stderr.decode():
                raise ValueError((label,native.returncode,native.stderr))
            print("both rejected",label,flush=True)


if __name__=="__main__":main()
