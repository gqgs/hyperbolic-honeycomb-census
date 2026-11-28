"""Independent pure-Python check of the complete p0_5 row tree.

The checker joins endpoints of disjoint directed paths. It does not use the
C++ verifier's dirty-walk scan or the generating search's row-choice logic.
Every contradiction or forced option follows from domain incompatibility,
a required row, or one polygon endomorphism equation. No model list or
expected numerical upper bound is used.
"""
import argparse
from collections import Counter
import lzma
from pathlib import Path
from time import monotonic
from three_cap_positive import table_data,lane

HERE=Path(__file__).resolve().parent


class Geometry:
    def __init__(self,name="p0_5"):
        n,s1,_,_,_,ow,rows,options=table_data(name)
        self.n=n
        self.rows=rows
        self.row_masks=[sum(1<<i for i in row) for row in rows]
        self.period=[lane(ow,x) for x in range(n)]
        self.bits=[1<<i for i in range(len(options))]
        self.index=[[-1]*n for _ in range(n)]
        self.moves=[]
        domains=[]; images=[]
        for i,(d,v) in enumerate(options):
            move=[];image=0
            for x in range(n):
                if d>>x&1:
                    y=lane(s1,lane(v,x))
                    if self.index[x][y]!=-1 or image>>y&1 or self.period[x]!=self.period[y]:
                        raise ValueError("invalid chart index, image or period")
                    self.index[x][y]=i;image|=1<<y
                    move.append((x,y,self.period[x]))
            self.moves.append(move);domains.append(d);images.append(image)
        self.clash=[0]*len(options)
        for i in range(len(options)):
            for j in range(i):
                if domains[i]&domains[j]:
                    self.clash[i]|=self.bits[j]
                    self.clash[j]|=self.bits[i]
                elif images[i]&images[j]:
                    raise ValueError("disjoint chart domains have intersecting images")
        if any(len(r)!=len(set(r)) or any(i!=j and not self.clash[i]&self.bits[j] for i in r for j in r)
               for r in rows):
            raise ValueError("nonexclusive row")
        # Each endpoint record encodes the other endpoint and the path length.
        # A real open path has fewer than p<=6 steps, so three length bits suffice.
        if min(self.period)<2 or max(self.period)>6:raise ValueError("unexpected period")
        singleton=[x<<3 for x in range(n)]
        self.empty=(0,0,singleton,singleton)

    def add(self,state,i,conflict):
        chosen,forbidden,old_left,old_right=state
        if forbidden & self.bits[i]:return None
        if chosen & self.bits[i]:return state
        left,right=old_left.copy(),old_right.copy()
        queued=[i]
        for k in queued:
            bit=self.bits[k]
            if forbidden & bit:return None
            if chosen & bit:continue
            chosen|=bit
            forbidden|=conflict[k]
            for x,y,p in self.moves[k]:
                head=left[x];tail=right[y]
                a=head>>3;b=tail>>3
                # Adding x->y closes one cycle or joins two distinct open paths.
                if a==y:
                    if p % ((head & 7)+1):return None
                    continue
                length=(head&7)+1+(tail&7)
                if length>=p:return None
                left[b]=(a<<3)|length;right[a]=(b<<3)|length
                if length==p-1:
                    h=self.index[b][a]
                    if h<0 or forbidden & self.bits[h]:return None
                    if not chosen & self.bits[h]:queued.append(h)
        return chosen,forbidden,left,right

    def precompute(self):
        n=len(self.bits)
        conflict=self.clash.copy();singles=0
        for i in range(n):
            s=self.add(self.empty,i,self.clash)
            if s is None:singles|=self.bits[i];continue
            for j in range(i+1,n):
                if not (conflict[i]&self.bits[j]) and self.add(s,j,self.clash) is None:
                    conflict[i]|=self.bits[j];conflict[j]|=self.bits[i]
        self.pairs=conflict
        self.root=(0,singles,self.empty[2],self.empty[3])


def verify(packet,breakdown=False,name="p0_5"):
    g=Geometry(name);g.precompute()
    stats=Counter();pos=0;children=[]
    def walk(s,depth):
        nonlocal pos
        if depth>len(g.rows) or pos>=len(packet):raise ValueError("malformed tree")
        r=packet[pos];pos+=1;stats["nodes"]+=1
        if r==len(g.rows):
            if any((s[0]&rm).bit_count()!=1 for rm in g.row_masks):
                raise ValueError("terminal has an undetermined row")
            stats["terminals"]+=1;return 1
        if r>=len(g.rows):raise ValueError("invalid row")
        row=g.rows[r];width=(len(row)+7)//8
        if pos+width>len(packet):raise ValueError("truncated bitmap")
        live=int.from_bytes(packet[pos:pos+width],"little");pos+=width
        if live>>len(row):raise ValueError("bitmap outside row")
        total=0
        for local,i in enumerate(row):
            keep=live>>local&1
            if s[1]&g.bits[i]:
                if keep:raise ValueError("impossible advertised child")
                stats["pair"]+=1;continue
            t=g.add(s,i,g.pairs)
            if t is None:
                if keep:raise ValueError("geometrically impossible advertised child")
                stats["walk"]+=1
            elif not keep:
                raise ValueError("omitted branch has no geometric obstruction")
            else:
                value=walk(t,depth+1);total+=value
                if depth==0:children.append((i,value))
        return total
    upper=walk(g.root,0)
    if pos!=len(packet):raise ValueError("trailing row records")
    if breakdown:print("root option bounds",children)
    return upper,stats


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--packet",type=Path,default=HERE/"p05_upper_rows.bin.xz")
    args=p.parse_args();start=monotonic()
    upper,stats=verify(lzma.decompress(args.packet.read_bytes()),True)
    print("upper",upper,dict(stats),"seconds",round(monotonic()-start,2))
