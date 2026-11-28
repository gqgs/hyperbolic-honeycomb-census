"""Extract a genuine twelve-leaf split and produce its Lean proof from the packed selector.

This small trace generator uses forward-only polygon scans and emits explicit
flag, ordered-chart and final-flag witnesses. The exported Lean theorem has
no assumption about the geometric checker or validity of the parent tree.
"""
import argparse
import lzma
from pathlib import Path
from three_cap_positive import table_data,lane

HERE=Path(__file__).resolve().parent
SEED=(4,347,49,95,373,379,147,83,229)


def literal(xs):return "["+",".join(map(str,xs))+"]"


def geometry():
    n,s1,_,_,_,ow,rows,options=table_data("p0_5")
    arcs=[];lookup={}
    for i,(domain,v) in enumerate(options):
        step={x:lane(s1,lane(v,x)) for x in range(n) if domain>>x&1}
        for x,y in step.items():
            if (x,y) in lookup:raise ValueError("ambiguous chart")
            lookup[x,y]=i
        arcs.append(step)
    return n,[lane(ow,x) for x in range(n)],rows,arcs,lookup


def close(m,geom):
    n,period,_,arcs,index=geom
    events=[]
    while True:
        moves={}
        left=m
        while left:
            bit=left&-left;left-=bit;i=bit.bit_length()-1
            for x,y in arcs[i].items():
                if x in moves:return events,m,("clash",i,moves[x][0],x)
                moves[x]=i,y
        for x in range(n):
            z=x;route=[]
            for _ in range(period[x]-1):
                if z not in moves:break
                i,z=moves[z];route.append(i)
            else:
                i=index.get((z,x))
                if i is None:return events,m,("miss",x,route,z)
                if not m>>i&1:
                    events.append((m,i,x,route,z))
                    m|=1<<i
                    break
        else:return events,m,None


def nodes(data,rows,path):
    found=None
    def visit(pos,depth,prefix):
        nonlocal found
        start=pos;r=data[pos];pos+=1
        if r==len(rows):return pos,1
        width=(len(rows[r])+7)//8
        b=int.from_bytes(data[pos:pos+width],"little");pos+=width
        total=0;kids={}
        for j,i in enumerate(rows[r]):
            if b>>j&1:
                pos,v=visit(pos,depth+1,prefix+(i,) if prefix is not None and
                            depth<len(path) and i==path[depth] else None)
                kids[i]=v;total+=v
        if prefix==path:found=start,r,kids,total
        return pos,total
    end,root=visit(0,0,())
    if end!=len(data) or found is None:raise ValueError("requested subtree missing")
    return found


def sample():
    g=geometry();rows=g[2]
    data=lzma.decompress((HERE/"p05_upper_rows.bin.xz").read_bytes())
    start,r,admitted,total=nodes(data,rows,SEED)
    if not all(x==1 for x in admitted.values()):raise ValueError("expected terminal children")
    lines=["import P05UpperRowRules","","namespace Census.P05UpperRows.Sample",
           "open TrivialMask TrivialChain.p0_5","set_option Elab.async false",
           "set_option maxHeartbeats 0","set_option maxRecDepth 100000","set_option exponentiation.threshold 2048",""]
    number=0
    def decl(m,value,term):
        nonlocal number
        number+=1;name="n"+str(number)
        lines.extend([f"private theorem {name} : count problem {m} = {value} :=",term,""])
        return name
    def witness(x,route,z):return f"⟨{x},{literal(route)},{z}⟩"
    def rewind(events,val,end):
        for m,i,x,path,z in reversed(events):
            w=witness(x,path,z)
            end=decl(m,val,f"  (close_eq {m} {i} {w} (by decide +kernel) (by decide +kernel)).trans {end}")
        return end
    def cutoff(m):
        ev,closed,failure=close(m,g)
        if failure is None:
            if not all(sum(closed>>i&1 for i in row)==1 for row in rows):
                raise ValueError("open child")
            val=1;term=f"  terminal_one {closed} (by decide +kernel) (by decide +kernel)"
        else:
            val=0
            if failure[0]=="clash":
                _,i,j,x=failure;term=f"  clash_zero {closed} {i} {j} {x} (by decide +kernel)"
            else:
                _,x,path,z=failure;w=witness(x,path,z)
                term=f"  missing_zero {closed} {w} (by decide +kernel) (by decide +kernel)"
        return val,rewind(ev,val,decl(closed,val,term))
    seed=sum(1<<i for i in SEED)
    ev,m,failed=close(seed,g)
    if failed:raise ValueError("empty fan root")
    branches=[cutoff(m|1<<i) for i in rows[r]]
    if [v for v,_ in branches]!=[admitted.get(i,0) for i in rows[r]]:raise ValueError("tree validation mismatch")
    tail="(show rowSum "+str(m)+" [] = 0 from rfl)";last=0
    for i,(val,thm) in reversed(list(zip(rows[r],branches))):
        tail=f"(plus {m} {i} (a := {val}) (b := {last}) {thm}\n    {tail})";last+=val
    root=decl(m,total,f"  row_eq {m} {r} {literal(rows[r])} {total} (by decide +kernel)\n    {tail}")
    end=rewind(ev,total,root)
    lines+=["/-- All original selector completions of this nine-option seed. -/",
            f"theorem completions : count problem (mask {literal(SEED)}) = {total} := {end}",
            "#print axioms completions","end Census.P05UpperRows.Sample"]
    (HERE/"P05UpperRowSample.lean").write_text("\n".join(lines)+"\n")
    print("offset",start,"row",r,"mass",total,"proof declarations",number)


if __name__=="__main__":sample()
