"""Compile original p2_5 bit-column projections onto the proper named tables.

The input packet names a target and projection. The verifier recomputes the
source chart candidates for every pulled-back target flag using the original
option domains and values. A bucket is checked simultaneously on each lane.
"""
import argparse
from collections import defaultdict, deque
from functools import lru_cache
from hashlib import sha256
import lzma
from pathlib import Path
import shutil

from archive_coverage import BIG, CASES, HERE, NAMES, bits, marks, named, projections, table
from archive_positive import tree
from three_cap_positive import lane

SOURCE = "p2_5"
WIDTH = BIG[SOURCE]
PACKET = HERE / "archive_coverage.xz"
DIGEST = "fb228e26fc1d017dbf4f9cf5b3f51ab125c33846f0d5f806eb9b4b62b344be5e"
PROPER = ("p2_0","p2_1","p2_2")
HEAD = ["namespace Census.CoverageColumns.P25", "open TrivialPositive TrivialMask",
        "set_option maxHeartbeats 0","set_option maxRecDepth 120000",
        "set_option exponentiation.threshold 4096"]
END = "end Census.CoverageColumns.P25"


def groups():
    blob = PACKET.read_bytes()
    if sha256(blob).hexdigest() != DIGEST:
        raise ValueError("unexpected archive projection input")
    raw = lzma.decompress(blob)
    offset = sum(BIG[n] if n in BIG else len(marks(n, [])) for n in NAMES[:NAMES.index(SOURCE)])
    records = [(n, pos, m) for n in CASES for pos, m in enumerate(named()[n])]
    buckets = defaultdict(int)
    for j in range(WIDTH):
        start = 3 * (offset + j)
        word = int.from_bytes(raw[start:start+3], "little")
        name, pos, mask = records[word % 16384]
        buckets[name, word // 16384, pos, mask] |= 1 << j
    return buckets


@lru_cache(None)
def frames(name):
    return dict(projections(SOURCE, name))


def emit(out, selected):
    n, *_, source = table(SOURCE)
    owner = [[(i, lane(v,x)) for i,(d,v) in enumerate(source) if d>>x & 1] for x in range(n)]
    output = []
    for name in ["CoverageColumns","CoverageColumnsGeometry","CoverageAnchorGeometry"]:
        shutil.copyfile(HERE/(name+".lean"),out/(name+".lean"))
        output.append(name)
    def save(name, imports, lines):
        (out/(name+".lean")).write_text("\n".join([*(f"import {d}" for d in imports),*HEAD,*lines,END,""]))
        output.append(name)
    roots=[]
    if "p2_2" in selected:
        _,_,r2,r3,*_=table(SOURCE)
        routes={}
        for x in range(n):
            if x in routes:
                continue
            roots.append(x)
            routes[x]=[]
            queue=deque([x])
            while queue:
                u=queue.popleft()
                for d,r in enumerate([r2,r3]):
                    v=lane(r,u)
                    if v not in routes:
                        routes[v]=[bool(d),*routes[u]]
                        queue.append(v)
        save("CoverageP25AnchorList",["CoverageColumns"],[f"def anchors : List Nat := {roots}"])
        words=["["+(",".join(str(z).lower() for z in routes[x]))+"]" for x in range(n)]
        # Small vector pages avoid elaborating one nested literal for all flags.
        definitions=[]
        for x in range(0,n,16):
            definitions.append(f"private def path{x//16} : Array (List Bool) := #["+",".join(words[x:x+16])+"]")
        def dispatch(lo,hi):
            if lo+1==hi:return f"(path{lo}[x%16]?).getD []"
            mid=(lo+hi)//2
            return f"(if x<{16*mid} then {dispatch(lo,mid)} else {dispatch(mid,hi)})"
        definitions += [f"def path (x : Nat) := {dispatch(0,(n+15)//16)}",
                        f"private def gate (x : Nat) := anchors.contains (ArchiveCoverage.walk23 {SOURCE} x (path x))"]
        pieces=[]
        for x in range(0,n,12):
            z=min(n-x,12);tag=f"pathSet{x}"
            definitions.append(f"private theorem {tag} : sections gate {x} {z}=true := by decide +kernel")
            pieces.append(tag)
        join=tree(pieces,lambda a,b:f"(sections_join {a} {b})")
        definitions += [f"theorem anchored : ArchiveCoverage.AnchorCover {SOURCE} anchors := by",
                        f"  have valid : ∀ x<{SOURCE}.n, gate x=true := sections_all {join}",
                        "  intro x bound","  exact ⟨path x,List.contains_iff_mem.mp (valid x bound)⟩",
                        "#print axioms anchored"]
        save("CoverageP25AnchorGeometry",["CoverageAnchorGeometry","CoverageP25AnchorList","Tables"],definitions)
    buckets = groups()
    parts = []
    for target in selected:
        short=target.upper().replace("_","")
        pair=f"CoverageP25To{short}"
        source_sum=0
        specs=[]
        for (name,root,pos,mask), bucket in sorted(buckets.items()):
            if name!=target:
                continue
            if source_sum & bucket:
                raise ValueError("intersecting bucket witnesses")
            source_sum |= bucket
            target_ids=list(bits(mask))
            h=frames(target)[root]
            target_options=table(target)[-1]
            code=f"{short}R{root}T{pos}"
            mod=pair+f"R{root}T{pos}"
            specs.append((code,mod))
            target_word=sum(y << (9*x) for x,y in enumerate(h))
            data=[]
            for x,hx in enumerate(h):
                active=[k for k in target_ids if target_options[k][0]>>hx & 1]
                if len(active)!=1:
                    raise ValueError("target does not specify an owner")
                k=active[0]
                y=lane(target_options[k][1],hx)
                choices=[i for i,z in owner[x] if h[z]==y]
                if not choices:
                    raise ValueError("target lane has no candidate source chart")
                data.append(f"⟨{k},[{','.join(map(str,choices))}]⟩")
            blocks=[]
            for first in range(0,n,24):
                blocks.append(f"([{','.join(data[first:first+24])}] : List Lane)")
            def lookup(begin,end):
                if begin+1==end:
                    return f"(d{code}_{begin}[x%24]?).getD default"
                mid=(begin+end)//2
                return f"(if x < {24*mid} then {lookup(begin,mid)} else {lookup(mid,end)})"
            lines=[f"def h{code} : Nat := {hex(target_word)}",
                   f"def b{code} : Nat := {hex(bucket)}", f"def t{code} : List Nat := {target_ids}"]
            compact = target == "p2_2"
            gate=f"def gate{code} := test {SOURCE} {target} TrivialPositiveP25N31912.columns h{code} b{code} t{code} data{code}"
            if compact:
                choices = [data[x] for x in roots]
                index = sum(j << (9*x) for j,x in enumerate(roots))
                lines += [f"private def book{code} : Array Lane := #["+",".join(choices)+"]",
                          f"def data{code} (x : Nat) : Lane := (book{code}[slot {hex(index)} x]?).getD default",
                          gate,
                          f"theorem checked{code} : ∀ x∈anchors, gate{code} x=true := List.all_eq_true.mp (by decide +kernel : anchors.all gate{code}=true)"]
                save(mod,["CoverageP25AnchorList","TrivialPositiveP25N31912Columns"],lines)
            else:
                lines += [f"private def d{code}_{i} := {v}" for i,v in enumerate(blocks)]
                lines += [f"def data{code} (x : Nat) : Lane := {lookup(0,len(blocks))}",gate]
                parts1=[]
                for x in range(0,n,12):
                    z=min(12,n-x)
                    lines.append(f"private theorem lane{code}_{x} : sections gate{code} {x} {z}=true := by decide +kernel")
                    parts1.append(f"lane{code}_{x}")
                guide=tree(parts1,lambda a,b:f"(sections_join {a} {b})")
                lines += [f"theorem checked{code} : ∀ x<{SOURCE}.n, gate{code} x=true := sections_all {guide}"]
                save(mod,["CoverageColumns","TrivialPositiveP25N31912Columns"],lines)

        # Each target record and projection names its membership explicitly.
        lines=["open ArchiveCoverage ArchiveCoverage.LargeMaps"]
        for code, mod in specs:
            nroot=int(code.split("R")[1].split("T")[0]); pos=int(code.split("T")[1])
            m=named()[target][pos]
            tag=32+int(target[-1])
            lemma="equivalentAnchorBucket" if target=="p2_2" else "equivalentBucket"
            anchors_proof=" anchored" if target=="p2_2" else ""
            lines += [f"theorem covers{code} (j : Nat) (hit : b{code}.testBit j=true) :",
                      f"    Covered p2_5 (mask (ids p2_5 TrivialPositiveP25N31912.columns j)) := by",
                      f"  have member : mask t{code}∈m{target[1:]} := by decide +kernel",
                      f"  exact ⟨({tag},mask t{code}),{target},registerP25To{short} member,rfl,",
                      f"    {lemma} (h:=h{code}) (data:=data{code}) fixedP25To{short}R{nroot} cleanP25 clean{short}{anchors_proof} checked{code} j hit⟩"]
        keys=[f"b{c}" for c,_ in specs]
        exp=tree(keys,lambda a,b:f"({a} ||| {b})")
        cover=f"live{short}"
        numeric = pair+"Numbers"
        stats = [f"def {cover} : Nat := {exp}",
                 f"private def lit{short} : Nat := {hex(source_sum)}",
                 f"private theorem litEq : {cover} = lit{short} := by decide +kernel",
                 "private theorem plusRanges {f : Nat → Bool} {s n k a b : Nat}",
                 "    (left : (List.range' s n).countP f=a) (right : (List.range' (s+n) k).countP f=b) :",
                 "    (List.range' s (n+k)).countP f=a+b := by",
                 "  rw [←List.range'_append_1,List.countP_append,left,right]"]
        records = []
        for start in range(0,WIDTH,256):
            size=min(256, WIDTH-start)
            total=((source_sum >> start) & ((1 << size)-1)).bit_count()
            name=f"seg{short}_{start}"
            stats.append(f"private theorem {name} : (List.range' {start} {size}).countP lit{short}.testBit={total} := by decide +kernel")
            records.append((name,start,size,total))
        while len(records)>1:
            nxt=[]
            for idx in range(0,len(records),2):
                l,x,n,a=records[idx]
                if idx+1==len(records):
                    nxt.append(records[idx]);continue
                r,_,k,b=records[idx+1]
                tag0=f"sum{short}_{x}_{n+k}"
                stats.append(f"private theorem {tag0} : (List.range' {x} {n+k}).countP lit{short}.testBit={a+b} := @plusRanges lit{short}.testBit {x} {n} {k} {a} {b} {l} {r}")
                nxt.append((tag0,x,n+k,a+b))
            records=nxt
        stats.extend([f"theorem {cover}_size : ((List.range {WIDTH}).countP {cover}.testBit)={source_sum.bit_count()} := by",
                      f"  rw [List.range_eq_range',litEq]",f"  exact {records[0][0]}"])
        save(numeric,[mod for _,mod in specs],stats)
        lines += [f"theorem {cover}_coverage (j : Nat) (hit : {cover}.testBit j=true) :",
                  f"    Covered p2_5 (mask (ids p2_5 TrivialPositiveP25N31912.columns j)) := by",
                  f"  simp only [{cover},Nat.testBit_or,Bool.or_eq_true] at hit"]
        # Follow the same balanced tree as the bitwise union; after simp each leaf has one bucket.
        def cases(names):
            if len(names)==1:
                return f"(covers{names[0]} j)"
            mid=len(names)//2
            return f"(fun z => Or.elim z {cases(names[:mid])} {cases(names[mid:])})"
        lines.append("  exact "+cases([c for c,_ in specs])+" hit")
        lines.append(f"#print axioms {cover}_coverage")
        save(pair+"Covered",["CoverageP25AnchorGeometry" if target=="p2_2" else "CoverageColumnsGeometry",f"ArchiveCoverageLargeP25{short}",numeric],lines)
        parts.append(pair+"Covered")
        print(target,len(specs),"buckets",source_sum.bit_count(),"source slots",flush=True)
    (out/"replay.modules").write_text("\n".join(output)+"\n")
    return output


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("output",type=Path)
    ap.add_argument("--targets",nargs="+",choices=PROPER,default=list(PROPER))
    args=ap.parse_args()
    out=args.output.resolve()
    if out==HERE:
        ap.error("select a separate generated-module directory")
    out.mkdir(parents=True,exist_ok=True)
    emit(out,args.targets)
