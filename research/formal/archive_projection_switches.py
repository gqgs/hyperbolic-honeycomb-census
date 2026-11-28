"""Route the two raw positive column tables under their two generating chart symmetries.

The proposed switches come from the private raw-mask ordering. Lean checks their
disjointness and compares each transported **original** bit column to the actual
permuted original chart column. No raw valid-end enumeration is used.
"""
import argparse
from pathlib import Path
import shutil
from archive_projection_columns import HERE, BIG, SOURCES, buckets, columns, bits, marks, sid
from archive_positive import tree
from p05_wide_symmetry import permutations


def network(mapping):
    """Route a permutation by 2k-1 switch stages, each on equal-stride disjoint pairs."""
    n=len(mapping);k=(n-1).bit_length()
    assert len(set(mapping))==n and min(mapping)==0 and max(mapping)==n-1
    profiles=[0]*(2*k-1)
    perm=mapping+list(range(n,1<<k))
    def recurse(p,depth,prefix):
        if len(p)==2:
            if p[0]: profiles[depth] |= 1<<prefix
            return
        inv=[0]*len(p)
        for i,j in enumerate(p):
            inv[j]=i
        color=[-1]*len(p);q=[]
        for i in range(len(p)):
            if color[i]>=0:continue
            color[i]=0;q.append(i)
            while q:
                v=q.pop()
                for w in (v^1,inv[p[v]^1]):
                    if color[w]<0:
                        color[w]=color[v]^1;q.append(w)
                    assert color[w]==1-color[v]
        left=[];right=[]
        lower=0;upper=0
        for i in range(0,len(p),2):
            if color[i]: lower |= 1<<(prefix+(i<<depth))
            if color[inv[i]]: upper |= 1<<(prefix+(i<<depth))
            left.append(p[i+color[i]]//2)
            right.append(p[i+1-color[i]]//2)
        profiles[depth] |= lower
        profiles[-1-depth] |= upper
        recurse(left,depth+1,prefix)
        recurse(right,depth+1,prefix+(1<<depth))
    recurse(perm,0,0)
    full=(1<<(1<<k))-1
    layers=[]
    for i,lo in enumerate(profiles):
        d=1<<min(i,2*k-2-i)
        hi=lo<<d;stay=full^(lo|hi)
        assert not lo&hi and not lo&stay and not hi&stay
        layers.append((d,lo,hi,stay))
    return layers


def move(layers,w):
    for d,lo,hi,stay in layers:
        w=((w>>d)&lo)|((w<<d)&hi)|(w&stay)
    return w


def emit(out,source,k,limit):
    out.mkdir(parents=True,exist_ok=True)
    short=sid(source);stem="ArchiveSwitch"+short+"G"+str(k)
    space="Census.ArchiveProjection.Routing."+short+f".G{k}"
    width=BIG[source];cols=f"TrivialPositive{short}N{width}"
    shutil.copyfile(HERE/"ArchiveProjectionRouting.lean",out/"ArchiveProjectionRouting.lean")
    _,flags,charts=next(permutations(int(source[1]),int(source[-1]),[k]))
    assert all(charts[charts[i]]==i for i in range(len(charts)))
    raw=marks(source,[]);index={m:i for i,m in enumerate(raw)}
    targets=[index[sum(1<<charts[i] for i in bits(m))] for m in raw]
    rules=network(targets)
    cs=columns(HERE/(".trivial-positive/p"+source[1])/(cols+"Columns.lean"))
    assert all(move(rules,w)==cs[charts[i]] for i,w in enumerate(cs))
    packet=buckets(source)
    region=0
    for (t,r,j,m),w in packet.items():
        if t==source and r==0:region|=w
    expected=sum(1<<targets[i] for i in bits(region))
    assert move(rules,region)==expected
    nth="ArchiveProjectionRouting";order=[nth]
    def save(mod,imports,body):
        (out/(mod+".lean")).write_text("\n".join([*("import "+i for i in imports),"namespace "+space,
            "open Census","set_option maxRecDepth 120000","set_option maxHeartbeats 0",
            "set_option exponentiation.threshold 35000",*body,"end "+space,""]))
        order.append(mod)
    numeric=stem+"Data"
    fp=sum(v<<(9*i) for i,v in enumerate(flags));w=10 if len(charts)>512 else 9
    perm=sum(v<<(w*i) for i,v in enumerate(charts))
    ns=[]
    for i in range(0,len(rules),4):
        m=stem+f"Layers{i}";ns.append(m)
        body=[f"def layer{j} : Layer := ⟨{d},{hex(lo)},{hex(hi)},{hex(stay)}⟩" for j,(d,lo,hi,stay) in enumerate(rules[i:i+4],i)]
        save(m,[nth],body)
    save(numeric,[*ns,cols+"Columns"],[
        f"def layers : List Layer := ["+",".join(f"layer{i}" for i in range(len(rules)))+"]",
        f"def chart (i : Nat) := ({hex(perm)} >>> ({w}*i))%{1<<w}",
        f"def flags : Nat := {hex(fp)}",f"def rootRegion : Nat := {hex(region)}",
        f"def nextRegion : Nat := {hex(expected)}",f"def check (i : Nat) := run layers ({cols}.columns i)=={cols}.columns (chart i)"])
    proof=stem+"Region"
    save(proof,[numeric],[f"theorem legal : layers.all Layer.ok=true := by decide +kernel",
        "theorem stepRegion : run layers rootRegion=nextRegion := by decide +kernel","#print axioms legal","#print axioms stepRegion"])
    n=len(charts) if limit is None else min(limit,len(charts));section=[]
    for lo in range(0,n,8):
        nm=stem+f"B{lo:03}";lines=[]
        for i in range(lo,min(lo+8,n),2):
            n0=min(2,n-i);pr=f"h{i}"
            lines.append(f"theorem {pr} : TrivialPositive.sections check {i} {n0}=true := by decide +kernel");section.append(pr)
        save(nm,[numeric],lines)
    split=tree(section,lambda a,b:f"(TrivialPositive.sections_join {a} {b})")
    done=stem+"Checked"
    pre=[stem+f"B{i:03}" for i in range(0,n,8)]
    save(done,[proof,*pre],[
        f"theorem all : ∀ i<{n}, run layers ({cols}.columns i)={cols}.columns (chart i) := by",
        f"  intro i hi","  exact beq_iff_eq.mp (TrivialPositive.sections_all "+split+" i hi)",
        f"theorem rows (j : Nat) (hit : nextRegion.testBit j=true) : ∃ u, rootRegion.testBit u=true ∧",
        f"    ∀ i<{n}, ({cols}.columns (chart i)).testBit j=({cols}.columns i).testBit u :=",
        "  columns legal stepRegion all j hit","#print axioms rows"])
    (out/(stem+".modules")).write_text("\n".join(order)+"\n")
    print(source,k,flags[0],len(rules),len(cs),n,"raw index permutation, bit columns, emitted columns",flush=True)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("out",type=Path);p.add_argument("source",choices=SOURCES)
    p.add_argument("generator",choices=[1,2],type=int);p.add_argument("--limit",type=int)
    a=p.parse_args();emit(a.out,a.source,a.generator,a.limit)
