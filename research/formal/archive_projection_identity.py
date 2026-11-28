"""Verify the identity projection to the two self-target archives.

Each module reads one existing archive block and the original positive columns.
Choose --blocks to replay a bounded prefix of each table, or omit for the full
6,714 original positions whose candidate uses the identity flag map.
"""
from argparse import ArgumentParser
from pathlib import Path
import re
import shutil
from archive_projection_columns import SOURCES, BIG, HERE, buckets, bits, named, sid
from archive_coverage_maps import tag
from archive_positive import tree


def emit(out,limit):
    out.mkdir(parents=True,exist_ok=True)
    shutil.copyfile(HERE/"ArchiveProjectionIdentity.lean",out/"ArchiveProjectionIdentity.lean")
    shutil.copyfile(HERE/"ArchiveProjectionIdentityGeometry.lean",out/"ArchiveProjectionIdentityGeometry.lean")
    numeric=["ArchiveProjectionIdentity"];geometry=["ArchiveProjectionIdentityGeometry"]
    for s in SOURCES:
        short=sid(s);width=BIG[s];cols=f"TrivialPositive{short}N{width}"
        space=f"Census.ArchiveProjection.Identity.{short}"
        names=named()[s];pool="m"+s[1:]
        data=buckets(s)
        files=[];namesets=[];values=[];proofs=[]
        def save(n,imports,body):
            (out/(n+".lean")).write_text("\n".join([*("import "+i for i in imports),"namespace "+space,
                "open TrivialMask TrivialPositive","set_option maxRecDepth 120000","set_option maxHeartbeats 0",
                "set_option exponentiation.threshold 35000",*body,"end "+space,""]))
        maxn=(len(names)+39)//40
        blocks=maxn if limit is None else min(limit,maxn)
        total=0
        for ix in range(blocks):
            code=f"{short}I{ix}";mod="ArchiveProjection"+code
            word=0;entries=[]
            for j,m in enumerate(names[40*ix:40*(ix+1)],40*ix):
                live=data[s,0,j,m];assert live.bit_count()==1 and not (word&live)
                word|=live
                entries.append("⟨"+str(live.bit_length()-1)+",["+(",".join(map(str,bits(m))))+"]⟩")
            assert not total & word
            total|=word
            records=f"{pool}b{ix}"
            save(mod,["ArchiveProjectionIdentity","RuntimeData",cols+"Columns"],[
                f"private def witness{ix} : List Record := ["+",".join(entries)+"]",f"def live{ix} : Nat := {hex(word)}",
                f"theorem hit{ix} : Image {cols}.columns {records} live{ix} := by",
                f"  have check : test {cols}.columns {records} witness{ix}=true := by decide +kernel",
                f"  have bits : footprint witness{ix}=live{ix} := by decide +kernel",
                "  rw [←bits]","  exact sound check"])
            numeric.append(mod);files.append(mod);namesets.append(records);values.append(f"live{ix}");proofs.append(f"hit{ix}")
        stem="ArchiveProjection"+short+"Identity"
        sem=stem+"Geometry"
        # Reuse the exact binary append form used in the original archive.
        def build(lo,hi,lines):
            if lo+1==hi:return namesets[lo],values[lo],proofs[lo]
            mid=(lo+hi)//2;l,a,lp=build(lo,mid,lines);r,b,rp=build(mid,hi,lines)
            k=f"{lo}_{hi}"
            lines.extend([f"private def ms{k} := {l} ++ {r}",f"private def bs{k} := {a} ||| {b}",
                f"private theorem h{k} : Image {cols}.columns ms{k} bs{k} := join {lp} {rp}"])
            return "ms"+k,"bs"+k,"h"+k
        lines=[]
        final,union,sound=build(0,blocks,lines)
        lines.extend([f"def selected : Nat := {hex(total)}",f"private theorem region : {union}=selected := by decide +kernel"])
        if blocks==maxn:
            lines.extend([f"theorem image : Image {cols}.columns {pool} selected := region ▸ {sound}"])
        else:
            # Membership for the selected archive blocks. The register is originally
            # grouped in the same order, with division rounded down at each join.
            lines.extend([f"private theorem names_ok : ∀ m∈{final}, m∈{pool} := by",
                          f"  intro m hm","  simp only [List.mem_append] at hm ⊢" ])
            # Use per-leaf implications proven by list inclusion. For short blocks
            # keep the original append tree rather than reducing membership of big Nat literals.
            source=next(z for z in (HERE/"RuntimeData.lean").read_text().splitlines() if z.startswith(f"def {pool} :"))
            orig=source.split(":=",1)[1].strip()
            form=tree(namesets,lambda a,b:f"({a} ++ {b})")
            lines[-1:]=[f"  change m∈{form} at hm",f"  change m∈{orig}","  simp only [List.mem_append] at hm ⊢","  tauto"]
            lines.extend([f"theorem image : Image {cols}.columns {pool} selected := by",
                "  intro j h","  rw [←region] at h",f"  obtain ⟨m,mem,ok⟩ := {sound} j h","  exact ⟨m,names_ok m mem,ok⟩"])
        # The group footprint uses one bit for each distinct named mask.
        for ix in range(0,width,256):
            n=min(256,width-ix);k=((total>>ix)%(1<<n)).bit_count()
            lines.append(f"private theorem count{ix} : (List.range' {ix} {n}).countP selected.testBit={k} := by decide +kernel")
        def counts(lo,hi):
            if hi-lo==1:
                ix=lo*256
                return ix,min(width-ix,256),((total>>ix)%(1<<min(width-ix,256))).bit_count(),f"count{ix}"
            mid=(lo+hi)//2;x,n,a,h=counts(lo,mid);_,m,b,k=counts(mid,hi)
            id=f"n{x}_{n+m}"
            lines.append(f"private theorem {id} : (List.range' {x} {n+m}).countP selected.testBit={a+b} := @add selected.testBit {x} {n} {m} {a} {b} {h} {k}")
            return x,n+m,a+b,id
        lines.append("private theorem add {f : Nat→Bool} {x n m a b : Nat} (l : (List.range' x n).countP f=a) (r : (List.range' (x+n) m).countP f=b) : (List.range' x (n+m)).countP f=a+b := by rw [←List.range'_append_1,List.countP_append,l,r]")
        _,_,card,cert=counts(0,(width+255)//256)
        lines.extend([f"theorem size : (List.range {width}).countP selected.testBit={card} := by",
                      "  rw [List.range_eq_range']",f"  exact {cert}","#print axioms image","#print axioms size"])
        save(stem,files,lines);numeric.append(stem)
        save(sem,[stem,"ArchiveProjectionIdentityGeometry","TrivialMaskTables","ArchiveCoverageLarge"+short+short],[
            "open ArchiveCoverage LargeMaps",
            f"theorem covered (j : Nat) (hit : selected.testBit j=true) : Covered {s} (mask (ids {s} {cols}.columns j)) := by",
            "  obtain ⟨m,mem,h⟩ := image j hit",
            f"  exact ⟨({tag(s)},m),{s},register{short}To{short} mem,rfl,equivalent good_{s} h⟩",
            "#print axioms covered"])
        geometry.append(sem)
        print(s,blocks,"identity blocks,",total.bit_count(),"positions",flush=True)
    (out/"numeric.modules").write_text("\n".join(numeric)+"\n")
    (out/"geometry.modules").write_text("\n".join(geometry)+"\n")


if __name__=="__main__":
    p=ArgumentParser(description=__doc__);p.add_argument("out",type=Path);p.add_argument("--blocks",type=int)
    a=p.parse_args();emit(a.out,a.blocks)
