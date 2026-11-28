"""Generate exact archive projection certificates for p0_5 and p1_4 only.

The original assignment packet supplies candidate target indices and root images.
Every included source column and target chart is read back from the Lean inputs.
"""
import argparse
from collections import Counter, defaultdict, deque
from functools import cache
from hashlib import sha256
import lzma
from pathlib import Path
import re

from archive_coverage import BIG, CASES, NAMES, bits, marks, named, projections, table
from archive_coverage_maps import sid, tag
from archive_positive import tree
from coverage_columns_proper import DIGEST, HERE, PACKET
from three_cap_positive import lane

SOURCES = ("p0_5", "p1_4")


@cache
def buckets(source):
    packet = PACKET.read_bytes()
    if sha256(packet).hexdigest() != DIGEST:
        raise ValueError("unrecognized assignment packet")
    raw = lzma.decompress(packet)
    start = sum(BIG[n] if n in BIG else len(marks(n, [])) for n in NAMES[:NAMES.index(source)])
    records = [(t, i, m) for t in CASES for i, m in enumerate(named()[t])]
    result = defaultdict(int)
    for j in range(BIG[source]):
        off = 3*(start+j)
        word = int.from_bytes(raw[off:off+3], "little")
        t, i, m = records[word % 16384]
        result[t, word//16384, i, m] |= 1 << j
    return result


def info():
    for s in SOURCES:
        where = defaultdict(list)
        for (t,h,i,_), word in buckets(s).items():
            where[t].append((h,i,word.bit_count()))
        print(s, {t: (sum(k for _,_,k in rows),len({i for _,i,_ in rows}),len({h for h,_,_ in rows}))
                  for t,rows in sorted(where.items())})


def columns(file):
    raw = file.read_text()
    cs = []
    for lo, hi, vals in re.findall(r"^private def columnsPart(\d+)_(\d+) .*? := \(#\[([^\]]+)\]",raw,re.M):
        assert int(lo) == len(cs)
        cs.extend(int(v, 0) for v in vals.split(","))
        assert int(hi) == len(cs)
    return cs


def edge_points(source):
    n,_,s2,s3,*_ = table(source)
    paths = {}
    roots = []
    for x in range(n):
        if x in paths:
            continue
        roots.append(x)
        paths[x] = []
        todo = deque([x])
        while todo:
            u = todo.popleft()
            for d,s in enumerate((s2,s3)):
                v = lane(s,u)
                if v not in paths:
                    paths[v] = [d,*paths[u]]
                    todo.append(v)
    assert len(roots) == 30
    return roots, paths


def emit(out, targets=None, column_roots=None, *, first_root=False):
    out.mkdir(parents=True, exist_ok=True)
    orders = {"numeric": [], "geometry": []}
    for s in SOURCES:
        S = sid(s)
        prefix = "ArchiveProjection" + S + ("Rep" if first_root else "")
        namespace = "Census.ArchiveProjection." + S + (".Rep" if first_root else "")
        width = BIG[s]
        cols = "TrivialPositive" + S + "N" + str(width)
        cfile = cols + "Columns"
        folders = [*(column_roots or []), HERE/(".trivial-positive/p" + s[1])]
        cs = columns(next(d/(cfile+".lean") for d in folders if (d/(cfile+".lean")).exists()))
        n,*_,sides = table(s)
        assert len(cs) == len(sides)
        roots,paths = edge_points(s)
        packet = buckets(s)
        chosen = sorted({t for t,_,_,_ in packet if t!=s and (targets is None or t in targets)})
        if not chosen:
            continue
        def save(kind, name, imports, lines):
            src = "\n".join([*("import "+x for x in imports),"","namespace "+namespace,
                "open TrivialPositive TrivialMask CoverageColumns",
                "set_option maxRecDepth 120000","set_option maxHeartbeats 0",
                "set_option exponentiation.threshold 35000",*lines,"end "+namespace,""])
            (out/(name+".lean")).write_text(src)
            orders[kind].append(name)
        amod=prefix+"Anchors"
        save("numeric",amod,["CoverageColumns"],[f"def anchors : List Nat := {roots}"])
        # Compact encodings of words around directed edges, using binary stop bit 1.
        path_words = [2**len(paths[x]) + sum(i << k for k,i in enumerate(paths[x])) for x in range(n)]
        path_pack = sum(w << (9*x) for x,w in enumerate(path_words))
        assert max(path_words) < 512
        route = prefix+"Routes"
        save("numeric",route,[amod,"Tables"],[
            "def unpack : Nat → Nat → List Bool","  | 0,_ => []",
            "  | k+1,w => if w≤1 then [] else (w%2==1)::unpack k (w/2)",
            f"def path (x : Nat) := unpack 9 (slot {hex(path_pack)} x)",
            f"private def good (x : Nat) := anchors.contains ((path x).foldl (fun n b => slot (if b then {s}.s₃ else {s}.s₂) n) x)",
            f"theorem route : ∀ x : Fin {s}.n, good x.val=true := by decide +kernel",
            "#print axioms route"])
        anchorGeom=prefix+"AnchorGeometry"
        save("geometry",anchorGeom,[route,"CoverageAnchorGeometry"],[
            f"theorem anchored : ArchiveCoverage.AnchorCover {s} anchors := by",
            "  intro x hx","  exact ⟨path x,List.contains_iff_mem.mp (route ⟨x,hx⟩)⟩"])
        own = {x:[(i,lane(v,x)) for i,(d,v) in enumerate(sides) if d>>x&1] for x in roots}
        cert_targets=[]
        for t in chosen:
            T=sid(t); target_sides=table(t)[-1]
            hs=dict(projections(s,t))
            entries=[]; collective=0
            selected_root=min(r for candidate,r,_,_ in packet if candidate==t) if first_root else None
            for (t0,r,k,mt),w in sorted(packet.items()):
                if t0!=t or (first_root and r!=selected_root):continue
                assert not collective & w
                collective |= w
                h=hs[r]; encoded=sum(y << (9*x) for x,y in enumerate(h))
                all_ids=list(bits(mt))
                book=[];index=0
                for j,x in enumerate(roots):
                    active=[i for i in all_ids if target_sides[i][0]>>h[x]&1]
                    assert len(active)==1
                    ti=active[0]
                    y=lane(target_sides[ti][1],h[x])
                    options=[i for i,z in own[x] if h[z]==y and cs[i]&w]
                    # Cover whole assigned bitset with a short list. Every candidate
                    # is checked semantically by Lean, including its entire source column.
                    residual=w; kept=[]
                    while residual:
                        gain,i=max(((residual&cs[i]).bit_count(),i) for i in options)
                        assert gain
                        kept.append(i);residual &= ~cs[i]
                    book.append("⟨"+str(ti)+",["+(",".join(map(str,kept)))+"]⟩")
                    index |= j << (9*x)
                z=f"{T}R{r}T{k}"
                mod=prefix+z
                save("numeric",mod+"Data",[amod,cfile],[
                    f"def h{z} : Nat := {hex(encoded)}",f"def b{z} : Nat := {hex(w)}",f"def t{z} : List Nat := {all_ids}",
                    f"private def book{z} : Array Lane := #["+(",".join(book))+"]",
                    f"def d{z} (x : Nat) : Lane := (book{z}[slot {hex(index)} x]?).getD default",
                    f"def gate{z} := test {s} {t} {cols}.columns h{z} b{z} t{z} d{z}",
                    f"def item{z} (i : Nat) : Bool := gate{z} (anchors[i]?.getD 0)"])
                chunks = []
                for lo in range(0, 30, 3):
                    chunks.append(f"slice{z}_{lo}")
                joins = tree(chunks, lambda a,b:f"(sections_join {a} {b})")
                save("numeric",mod,[mod+"Data"],[
                    *(f"private theorem {nm} : sections item{z} {3*i} 3=true := by decide +kernel" for i,nm in enumerate(chunks)),
                    f"theorem rows{z} : ∀ x∈anchors, gate{z} x=true := by",
                    "  intro x hp","  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hp",
                    f"  have h := sections_all (f:=item{z}) (n:=30) {joins} i.val i.isLt",
                    f"  simpa only [item{z},List.getElem?_eq_getElem i.isLt,Option.getD_some,List.get_eq_getElem] using h",
                    f"#print axioms rows{z}"])
                entries.append((z,mod,r))
            count=collective.bit_count()
            ms=[m for _,m,_ in entries]
            stat=prefix+T+"Numbers"
            expr=tree(["b"+z for z,_,_ in entries],lambda a,b:f"({a} ||| {b})")
            lines=[f"def live{T} : Nat := {expr}", f"private def lit{T} : Nat := {hex(collective)}",
                f"private theorem valueEq{T} : live{T}=lit{T} := by decide +kernel",
                "private theorem addRanges {f : Nat → Bool} {s n k a b : Nat} (l : (List.range' s n).countP f=a) (r : (List.range' (s+n) k).countP f=b) : (List.range' s (n+k)).countP f=a+b := by rw [←List.range'_append_1,List.countP_append,l,r]"]
            receipts=[]
            for lo in range(0,width,192):
                ln=min(192,width-lo); cc=((collective>>lo)%(1<<ln)).bit_count()
                nm=f"part{T}_{lo}"
                lines.append(f"private theorem {nm} : (List.range' {lo} {ln}).countP lit{T}.testBit={cc} := by decide +kernel")
                receipts.append((lo,ln,cc,nm))
            while len(receipts)>1:
                new=[]
                for idx in range(0,len(receipts),2):
                    x,l1,v1,n1=receipts[idx]
                    if idx+1==len(receipts):
                        new.append(receipts[idx]);continue
                    _,l2,v2,n2=receipts[idx+1]
                    nm=f"sum{T}_{x}_{l1+l2}"
                    lines.append(f"private theorem {nm} : (List.range' {x} {l1+l2}).countP lit{T}.testBit={v1+v2} := @addRanges lit{T}.testBit {x} {l1} {l2} {v1} {v2} {n1} {n2}")
                    new.append((x,l1+l2,v1+v2,nm))
                receipts=new
            lines += [f"theorem size{T} : (List.range {width}).countP live{T}.testBit={count} := by",
                f"  rw [List.range_eq_range',valueEq{T}]",f"  exact {receipts[0][-1]}",f"#print axioms size{T}"]
            save("numeric",stat,ms,lines)
            # The fixed rank maps, clean tables and actual target-list memberships come from
            # the checked archive. Geometry is emitted separately from the bounded arithmetic.
            geom=prefix+T+"Geometry"
            lines=["open ArchiveCoverage ArchiveCoverage.LargeMaps"]
            for z,_,r in entries:
                lines.extend([f"private theorem cover{z} (j : Nat) (hj : b{z}.testBit j=true) : Covered {s} (mask (ids {s} {cols}.columns j)) := by",
                      f"  have hm : mask t{z} ∈ m{t[1:]} := by decide +kernel",
                      f"  exact ⟨({tag(t)},mask t{z}),{t},register{S}To{T} hm,rfl,",
                      f"    equivalentAnchorBucket (h:=h{z}) (data:=d{z}) fixed{S}To{T}R{r} clean{S} clean{T} anchored rows{z} j hj⟩"])
            chooser=tree(["(cover"+z+" j)" for z,_,_ in entries],lambda a,b:f"(fun u => Or.elim u {a} {b})")
            lines.extend([f"theorem cover{T} (j : Nat) (hit : live{T}.testBit j=true) : Covered {s} (mask (ids {s} {cols}.columns j)) := by",
                  f"  simp only [live{T},Nat.testBit_or,Bool.or_eq_true] at hit",
                  f"  exact {chooser} hit",f"#print axioms cover{T}"])
            save("geometry",geom,[stat,anchorGeom,f"ArchiveCoverageLarge{S}{T}"],lines)
            cert_targets.append((T,count))
            print(s,t,count,len(entries),"buckets",flush=True)
        print(s,"proper subtotal",sum(k for _,k in cert_targets),flush=True)
    for kind,v in orders.items():
        (out/(kind+".modules")).write_text("\n".join(v)+"\n")
    return orders


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("out",type=Path,nargs="?")
    ap.add_argument("--targets",nargs="+")
    ap.add_argument("--columns",type=Path,action="append")
    args=ap.parse_args()
    if args.out:
        emit(args.out,args.targets,args.columns)
    else:
        info()
