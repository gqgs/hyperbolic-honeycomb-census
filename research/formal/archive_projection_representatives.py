"""Cover every remaining listed position by propagating proper-subgroup root representatives."""
from argparse import ArgumentParser
from pathlib import Path
from archive_positive import tree
from archive_projection_columns import BIG,SOURCES,buckets,bits,emit as anchored,marks,sid
from archive_projection_switches import move,network
from p05_wide_symmetry import permutations

TARGETS=("p0_1","p0_2","p1_1","p1_2","p1_3")

def emit(out):
    groups=anchored(out,targets=TARGETS,first_root=True)
    numeric=groups["numeric"];geometry=groups["geometry"]
    for s in SOURCES:
        S=sid(s);width=BIG[s];cols=f"TrivialPositive{S}N{width}.columns"
        space="Census.ArchiveProjection.Routing."+S+".Proper"
        deps=[];tables=sorted(t for t in TARGETS if t[1]==s[1])
        packet=buckets(s);chosen={t:min(r for u,r,_,_ in packet if u==t) for t in tables}
        prefix="ArchiveProjection"+S+"Rep"
        group=f"ArchiveProjection.{S}.Rep."
        base=0
        for (t,r,_,_),mask in packet.items():
            if t in tables and r==chosen[t]:base|=mask
        named=[group+"live"+sid(t) for t in tables]
        span=tree(named,lambda a,b:f"({a} ||| {b})")
        init=tree([group+"cover"+sid(t) for t in tables],lambda a,b:f"(joined {a} {b})")
        nums=[f"def region0 : Nat := {hex(base)}",f"theorem baseEq : {span}=region0 := by decide +kernel"]
        geom=[f"private theorem base : CoveredRegion {s} {cols} region0 := baseEq ▸ {init}"]
        ms=marks(s,[]);off={m:i for i,m in enumerate(ms)}
        data={k:(flags[0],network([off[sum(1<<c[i] for i in bits(m))] for m in ms])) for k,flags,c in permutations(int(s[1]),int(s[-1]),[1,2])}
        curr=base;old="base";earlierTarget="P00" if S=="P05" else "P10"
        earlierG="region3" if S=="P05" else "region2"
        first=f"(ArchiveProjection.{S}.live{earlierTarget} ||| Routing.{S}.{earlierG})"
        ops=[1,2,1] if S=="P05" else [1,2]
        for j,k in enumerate(ops,1):
            r,rules=data[k];x=move(rules,curr);curr|=x
            nums.extend([f"def extra{j} : Nat := {hex(x)}",f"def region{j} : Nat := {hex(curr)}",
                f"theorem step{j} : run G{k}.layers region{j-1}=extra{j} := by decide +kernel",
                f"theorem agg{j} : region{j-1} ||| extra{j}=region{j} := by decide +kernel"])
            comp=f"P05Relabel.compatible{k}" if S=="P05" else f"wideCompatible{k}"
            c=f"P05Relabel.c{k}" if S=="P05" else f"wide{k}";w=10 if S=="P05" else 9
            geom.extend([f"private theorem extraOk{j} : CoveredRegion {s} {cols} extra{j} := by",
                f"  apply advance (c:={c}) (w:={w}) {comp} ArchiveCoverage.LargeMaps.fixed{S}To{S}R{r}",
                f"    (fun i hi => ({comp}.charts i hi).leftInv) ArchiveCoverage.LargeMaps.clean{S} TrivialMask.good_{s}.toLayout _ {old}",
                f"  exact columns G{k}.legal step{j} G{k}.all",
                f"private theorem all{j} : CoveredRegion {s} {cols} region{j} := agg{j} ▸ joined {old} extraOk{j}"])
            old=f"all{j}"
        want=0
        for (t,_,_,_),mask in packet.items():
            if t in tables:want|=mask
        assert curr==want
        nums.extend([f"theorem disjoint : {first} &&& region{j}=0 := by decide +kernel",
            f"theorem terminal : {first} ||| region{j}=2^{width}-1 := by decide +kernel","#print axioms terminal"])
        geom.extend([f"theorem covered (j : Nat) (hj : j<{width}) : ArchiveCoverage.Covered {s} (TrivialMask.mask (TrivialPositive.ids {s} {cols} j)) := by",
            f"  apply joined Routing.{S}.properAndSelf {old} j","  rw [terminal,Nat.testBit_two_pow_sub_one]","  exact decide_eq_true_eq.mpr hj","#print axioms covered"])
        def save(stem,deps,lines,order):
            (out/(stem+".lean")).write_text("\n".join([*("import "+v for v in deps),"namespace "+space,
                "set_option maxRecDepth 120000","set_option maxHeartbeats 0","set_option exponentiation.threshold 35000",*lines,"end "+space,""]))
            order.append(stem)
        number="ArchiveOrbit"+S+"Terminal";sem=number+"Geometry"
        save(number,[f"ArchiveOrbit{S}Numbers",*(prefix+sid(t)+"Numbers" for t in tables)],nums,numeric)
        save(sem,[number,"ArchiveOrbit"+S+"Geometry",*(prefix+sid(t)+"Geometry" for t in tables)],geom,geometry)
        print(s,len(tables),base.bit_count(),curr.bit_count(),flush=True)
    for f,items in (("numeric.modules",numeric),("geometry.modules",geometry)):(out/f).write_text("\n".join(items)+"\n")


if __name__=="__main__":
    ap=ArgumentParser(description=__doc__);ap.add_argument("out",type=Path);emit(ap.parse_args().out)
