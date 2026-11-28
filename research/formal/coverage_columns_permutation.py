"""Generate isomorphic-chart coverage proofs for the p2_5 positive table.

Each rank-preserving flag permutation pulls a whole target option back to a
single source option. The substitution is checked once over the actual flags
in the target option domain. The dynamic check reads only selected target
options and their bits in the original 31,912-bit columns.
"""
import argparse
from pathlib import Path
import shutil

from archive_coverage import bits, lane, named, table
from archive_positive import tree
from coverage_columns_proper import HERE, WIDTH, frames, groups

PREFIX = "CoverageP25Iso"
SPACE = "Census.CoverageColumns.P25.Iso"
HEAD = ["namespace "+SPACE,"open TrivialMask TrivialPositive CoveragePermutation",
        "set_option maxHeartbeats 0", "set_option maxRecDepth 120000",
        "set_option exponentiation.threshold 33000"]
END = "end "+SPACE


def emit(out, roots=None):
    out.mkdir(parents=True,exist_ok=True)
    shutil.copyfile(HERE/"CoveragePermutation.lean",out/"CoveragePermutation.lean")
    order=["CoveragePermutation"]
    def save(name,deps,lines):
        (out/(name+".lean")).write_text("\n".join([*("import "+d for d in deps),*HEAD,*lines,END,""]))
        order.append(name)
    def lookup(first,last,prefix):
        if first+1==last:return f"(a{prefix}_{first}[i%16]?).getD default"
        mid=(first+last)//2
        return f"(if i<{mid*16} then {lookup(first,mid,prefix)} else {lookup(mid,last,prefix)})"
    name="p2_5"
    n,*_,opts=table(name)
    by_option={opt:i for i,opt in enumerate(map(tuple,opts))}
    masks=named()[name]
    packet=groups()
    maps=frames(name)
    if roots is None:
        roots=sorted({h for t,h,_,_ in packet if t==name})
    live_total=0
    joined_modules=[]
    for root in roots:
        h=maps[root]
        inv=[None]*n
        for x,z in enumerate(h):
            if inv[z] is not None:raise ValueError("noninjective flag map")
            inv[z]=x
        if None in inv:raise ValueError("flag map is not onto")
        def word(rows):return sum(v << (9*j) for j,v in enumerate(rows))
        code=f"R{root}"
        head=PREFIX+code
        palette=[]
        for domain,value in opts:
            domain_bits=list(bits(domain))
            key=(sum(1<<inv[x] for x in domain_bits),
                 sum(inv[lane(value,x)] << (9*inv[x]) for x in domain_bits))
            i=by_option[key]
            palette.append("⟨"+str(i)+",["+(",".join(map(str,domain_bits)))+"]⟩")
        pages=[palette[k:k+16] for k in range(0,len(palette),16)]
        defs=[f"def h{code} : Nat := {hex(word(h))}",f"def g{code} : Nat := {hex(word(inv))}"]
        defs += [f"private def a{code}_{i} : Array Pullback := #["+",".join(ar)+"]" for i,ar in enumerate(pages)]
        defs += [f"def pull{code} (i : Nat) : Pullback := {lookup(0,len(pages),code)}",
                 f"def staticAt{code} := chartOK p2_5 h{code} g{code} pull{code}"]
        data=head+"Data"
        save(data,["CoveragePermutation","RuntimeData","TrivialPositiveP25N31912Columns"],defs)
        # Keep the literal table pages in a separately compiled data module.
        # Bound reductions and compiler memory even under a cold cache.
        invmod=head+"Inverse"
        ilines=[]
        iparts=[]
        for x in range(0,n,12):
            z=min(n-x,12)
            tag=f"v{code}_{x}"
            ilines.append(f"private theorem {tag} : sections (inverses p2_5 h{code} g{code}) {x} {z}=true := by decide +kernel")
            iparts.append(tag)
        ij=tree(iparts,lambda a,b:f"(sections_join {a} {b})")
        ilines.append(f"theorem inverse{code} : ∀ x<p2_5.n, inverses p2_5 h{code} g{code} x=true := sections_all {ij}")
        save(invmod,[data],ilines)
        parts=[]
        policies=[]
        for lo in range(0,len(opts),32):
            slines=[]
            for i in range(lo,min(lo+32,len(opts)),4):
                k=min(len(opts)-i,4)
                slines.append(f"theorem s{code}_{i} : sections staticAt{code} {i} {k}=true := by decide +kernel")
                parts.append(f"s{code}_{i}")
            policy=head+f"Check{lo:03}"
            policies.append(policy)
            save(policy,[data],slines)
        lines=[]
        joins=[(i,min(4,len(opts)-i),tag) for i,tag in zip(range(0,len(opts),4),parts)]
        while len(joins)>1:
            level=[]
            for j in range(0,len(joins),2):
                x,n1,a=joins[j]
                if j+1==len(joins):
                    level.append(joins[j]);continue
                _,n2,b=joins[j+1]
                tag=f"join{code}_{x}_{n1+n2}"
                lines.append(f"private theorem {tag} : sections staticAt{code} {x} {n1+n2}=true := @sections_join staticAt{code} {x} {n1} {n2} {a} {b}")
                level.append((x,n1+n2,tag))
            joins=level
        header=head+"Policy"
        lines.append(f"theorem static{code} : ∀ i<p2_5.options.size, staticAt{code} i=true := @sections_all staticAt{code} {len(opts)} {joins[0][2]}")
        save(header,[invmod,*policies],lines)
        mods=[];sets=[];certs=[]
        for offset in range(0,len(masks),40):
            k=offset//40
            entries=[]; vec=0
            for pos,m in enumerate(masks[offset:offset+40],offset):
                bucket=packet[name,root,pos,m]
                if bucket.bit_count()!=1 or bucket & (vec|live_total):
                    raise ValueError("expected one disjoint raw index per target at each permutation")
                vec|=bucket
                j=bucket.bit_length()-1
                selected=list(bits(m))
                entries.append(f"⟨{j},["+(",".join(map(str,selected)))+"]⟩")
            live_total |=vec
            mname=f"m2_5b{k}";suffix=f"{code}B{k}"
            entries_name="e"+suffix;live="b"+suffix;cert="z"+suffix
            mod=head+f"Part{k:03}";mods.append(mod);sets.append(live);certs.append(cert)
            save(mod,[header],[
                f"private noncomputable def {entries_name} : List Entry := ["+",".join(entries)+"]",
                f"def {live} : Nat := {hex(vec)}",
                f"theorem {cert} : Image p2_5 TrivialPositiveP25N31912.columns h{code} {mname} {live} :=",
                f"  image_block inverse{code} static{code} (es:={entries_name}) (by decide +kernel) (by decide +kernel)"])
        join=head+"Joined"
        facts=[]
        def assemble(lo,hi):
            if lo+1==hi:
                return f"m2_5b{lo}",sets[lo],certs[lo]
            mid=(lo+hi)//2
            A,B,left=assemble(lo,mid); C,D,right=assemble(mid,hi)
            ref=f"{code}J{lo}_{hi}"
            pool="pool"+ref;slots="slots"+ref;proof="proof"+ref
            facts.extend([f"private def {pool} := {A} ++ {C}",f"private def {slots} := {B} ||| {D}",
                f"private theorem {proof} : Image p2_5 TrivialPositiveP25N31912.columns h{code} {pool} {slots} :=",
                f"  @image_join p2_5 TrivialPositiveP25N31912.columns h{code} {A} {C} {B} {D} {left} {right}"])
            return pool,slots,proof
        pool,setexpr,proof=assemble(0,len(sets))
        save(join,mods,[*facts,f"def live{code} : Nat := {setexpr}",
            f"theorem ready{code} : Image p2_5 TrivialPositiveP25N31912.columns h{code} m2_5 live{code} := {proof}"])
        joined_modules.append(join)
    if len(roots)==6:
        # The final numerical check covers all bounded raw indices, through
        # the original bit columns, allowing overlap between named targets.
        live=[f"liveR{r}" for r in roots]
        both=["liveP20","liveP21","liveP22",*live]
        large=tree(both,lambda a,b:f"({a} ||| {b})")
        ledger=PREFIX+"Ledger"
        save(ledger,[*joined_modules,*(f"CoverageP25ToP2{i}Numbers" for i in (0,1,2))],[
             "open Census.CoverageColumns.P25",
             f"def combined : Nat := {large}",f"theorem full : combined=2^{WIDTH}-1 := by decide +kernel",
             "theorem disjoint : List.Pairwise (fun (a b : Nat) => a &&& b = 0) ["+",".join(both)+"] := by decide +kernel"])
        geom=PREFIX+"Geometric"
        gs=["open ArchiveCoverage ArchiveCoverage.LargeMaps"]
        for r in roots:
            gs.extend([f"theorem coverR{r} (j : Nat) (hit : liveR{r}.testBit j=true) :",
                       "    Covered p2_5 (mask (ids p2_5 TrivialPositiveP25N31912.columns j)) := by",
                       f"  obtain ⟨m,mem,ok⟩ := readyR{r} j hit",
                       f"  exact ⟨(37,m),p2_5,registerP25ToP25 mem,rfl,equivalent_of_lanes fixedP25ToP25R{r} cleanP25 cleanP25 ok⟩"])
        save(geom,["ArchiveCoverageLargeP25P25",*joined_modules],gs)
        outmod="CoverageP25ColumnsCensus"
        limbs=["liveP20_coverage","liveP21_coverage","liveP22_coverage",*(f"coverR{r}" for r in roots)]
        funs=tree([f"({x} j)" for x in limbs],lambda a,b:f"(fun z => Or.elim z {a} {b})")
        save(outmod,[ledger,geom,"TrivialPositiveOrder","ArchiveCoverageRange",*(f"CoverageP25ToP2{i}Covered" for i in (0,1,2))],[
            "open ArchiveCoverage Census.CoverageColumns.P25",
            f"theorem original (j : Nat) (hj : j<{WIDTH}) : Covered p2_5 (mask (ids p2_5 TrivialPositiveP25N31912.columns j)) := by",
            "  have hit : combined.testBit j=true := (congrArg (fun n : Nat => n.testBit j) full).trans ((Nat.testBit_two_pow_sub_one 31912 j).trans (decide_eq_true_eq.mpr hj))",
            "  simp only [combined,Nat.testBit_or,Bool.or_eq_true] at hit",
            "  exact "+funs+" hit",
            f"theorem listed {{m : Nat}} (hm : m∈TrivialPositive.listed p2_5 TrivialPositiveP25N31912.columns {WIDTH}) : Covered p2_5 m := by",
            "  obtain ⟨j,mem,rfl⟩ := List.mem_map.mp hm",
            "  rw [row_mask]","  exact original j (List.mem_range.mp mem)",
            "open Geometry UniversalSite EndpointRegister RegisterGauge ArchiveAnchorArithmetic",
            "theorem geometric {rows : List Reading} (names : rows.map Reading.name=Archive.records)",
            "    (models : ∀ i : Fin rows.length, ArchiveAmbient.Model (rows.get i))",
            "    {is : List Nat} {e : Nat} (hp : p2_5∈suppliedTables) (a : Accepted p2_5 e)",
            "    (sol : is∈fullSolutions p2_5) (asm : assembled p2_5 is=some e) (u : Fin p2_5.n)",
            "    (elig : Eligible (family hp a u))",
            "    (raw : mask is∈TrivialPositive.listed p2_5 TrivialPositiveP25N31912.columns 31912) :",
            "    Quotient.mk ambient (⟨_,elig⟩ : Tiling) ∈",
            "      Set.range (fun i => Quotient.mk ambient (ArchiveAmbient.tiling models i)) :=",
            "  in_named_range names models hp a sol asm u elig (listed raw)",
            "#print axioms original",
            "#print axioms listed",
            "#print axioms geometric"])
    print(len(roots),"permutations;",live_total.bit_count(),"original source slots;",len(order),"modules",flush=True)
    (out/"permutation.modules").write_text("\n".join(order)+"\n")
    return order


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("output",type=Path)
    ap.add_argument("--roots",type=int,nargs="+")
    a=ap.parse_args()
    if a.output.resolve()==HERE:
        ap.error("select a separate output directory")
    emit(a.output,a.roots)
