from pathlib import Path
from collections import Counter
import argparse,json
from p05_chart2_pack import read
from p05_chart2_minimize import bits
from p05_chart2_zeros import NegativeIndex

def bank(paths):
    by={}
    for b,path in enumerate(paths):
        keys,_=read(path)
        for j,(m,n) in enumerate(keys):
            if n==0 and m not in by:
                by[m]=(b,j)
    # A stronger earlier clause can replace every use of its supersets.
    keep=NegativeIndex()
    for m in sorted(by,key=lambda k:(k.bit_count(),k)):
        if keep.first(m) is None:
            keep[m]=by[m]
    return keep

def main():
    p=argparse.ArgumentParser()
    p.add_argument('out',type=Path)
    p.add_argument('input',type=Path,nargs='+')
    a=p.parse_args()
    table=bank(a.input)
    with a.out.open('w') as f:
        for m,(b,j) in table.items():
            print(b,j,*bits(m),file=f)
    print("nondominated chart-2 zero cores",len(table),dict(sorted(Counter(m.bit_count() for m in table).items())))
if __name__=='__main__':main()
