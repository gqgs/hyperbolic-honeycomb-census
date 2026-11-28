"""Replay an unrestricted chart-2 upper bound using only the original flag
table and the geometric split tape. No endpoint models or blockers are read.
"""
import argparse
import hashlib
import lzma
import os
from pathlib import Path
import subprocess
import tempfile

from p05_upper_python import Geometry
from p05_upper_rows import actual_table,raw

HERE=Path(__file__).resolve().parent

def extract(packet,rows,option):
    spans={}
    def scan(pos,top=False):
        r=packet[pos];pos+=1
        if r==len(rows):return pos
        if r>=len(rows):raise ValueError("invalid row")
        width=(len(rows[r])+7)//8
        if pos+width>len(packet):raise ValueError("truncated row")
        flags=int.from_bytes(packet[pos:pos+width],"little");pos+=width
        if flags>>len(rows[r]):raise ValueError("extra row bits")
        for j,i in enumerate(rows[r]):
            if flags>>j&1:
                start=pos;pos=scan(pos)
                if top:spans[i]=(start,pos)
        return pos
    if scan(0,True)!=len(packet):raise ValueError("trailing records")
    a,b=spans[option]
    return packet[a:b]

def replay(packet,root,geo):
    pos=0;nodes=0;leaves=0
    def walk(state,depth):
        nonlocal pos,nodes,leaves
        if depth>len(geo.rows) or pos>=len(packet):raise ValueError("truncated or overdeep walk")
        row=packet[pos];pos+=1;nodes+=1
        if row==len(geo.rows):
            if not all((state[0]&r).bit_count()==1 for r in geo.row_masks):
                raise ValueError("terminal lacks a unique chart on each compulsory row")
            leaves+=1;return 1
        if row>=len(geo.rows):raise ValueError("row outside original table")
        indexes=geo.rows[row];width=(len(indexes)+7)//8
        if pos+width>len(packet):raise ValueError("truncated bitmap")
        mask=int.from_bytes(packet[pos:pos+width],"little");pos+=width
        if mask>>len(indexes):raise ValueError("invalid bitmap")
        subtotal=0
        for j,i in enumerate(indexes):
            child=geo.add(state,i,geo.pairs)
            if bool(mask>>j&1)!=(child is not None):
                raise ValueError("row split disagrees with independent chart propagation")
            if child is not None:subtotal+=walk(child,depth+1)
        return subtotal
    n=walk(root,0)
    if pos!=len(packet):raise ValueError("trailing packet records")
    return n,nodes,leaves

def main():
    arg=argparse.ArgumentParser(description=__doc__)
    arg.add_argument("--output",type=Path,help="optionally save the conditional compressed packet")
    arg.add_argument("--test-rejections",action="store_true",help="reject two malformed chart-2 proofs, including an unproved zero child")
    a=arg.parse_args()
    geo=Geometry();geo.precompute()
    tape=extract(lzma.decompress((HERE/"p05_upper_rows.bin.xz").read_bytes()),geo.rows,2)
    packed=lzma.compress(tape,preset=6)
    if a.output:a.output.write_bytes(packed)
    state=geo.add(geo.root,2,geo.pairs)
    if state is None:raise ValueError("root chart is geometrically inconsistent")
    python=replay(tape,state,geo)
    with tempfile.TemporaryDirectory(prefix="chart2-packet-") as d:
        work=Path(d);binary=work/"check";packet=work/"root2.bin";packet.write_bytes(tape)
        subprocess.run([os.environ.get("CXX","c++"),"-O3","-std=c++17",str(HERE/"p05_chart2_check.cpp"),"-o",str(binary)],check=True)
        original=raw(actual_table())
        out=subprocess.check_output([str(binary),str(packet),"2"],input=original)
        if a.test_rejections:
            # Removing chart 350 from the root choices preserves the true
            # count but suppresses a branch without proving it impossible.
            row=tape[0];j=geo.rows[row].index(350)
            omitted=bytearray(tape);omitted[1+j//8]&=~(1<<(j%8))
            mutants=[("unproved omission",bytes(omitted)),("false terminal",bytes([len(geo.rows)]))]
            for label,bad in mutants:
                try:replay(bad,state,geo)
                except ValueError:pass
                else:raise ValueError("Python accepted "+label)
                packet.write_bytes(bad)
                res=subprocess.run([str(binary),str(packet),"2"],input=original,capture_output=True)
                if res.returncode!=1:raise ValueError("C++ failed rejection: "+label)
                print("both rejected",label)
    native=tuple(map(int,out.split()))
    if native!=python:raise ValueError(("independent results disagree",native,python))
    print("upper",native[0],"records",native[1],"terminals",native[2],"compressed bytes",len(packed),
          "SHA256",hashlib.sha256(packed).hexdigest())
if __name__=="__main__":main()
