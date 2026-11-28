"""Measure and certify a bounded prefix of a released whole-upper CRUP1 packet."""
import argparse
import ast
import json
import lzma
import time
from pathlib import Path

from bit_rup_branch import build
from bit_rup_coprime import dictionary
from bit_rup_slice import sha
from trivial_search_check_upper import take, words
from trivial_search_indices import generate as generate_index

HERE = Path(__file__).resolve().parent
NS = "namespace Census.BitRup.UpperFlatPilot"
END = "end Census.BitRup.UpperFlatPilot"
OPTS = ["set_option maxRecDepth 150000", "set_option maxHeartbeats 0"]
PAGE = 8


def read_prefix(directory, name, count):
    base = directory/name
    originals, facts = [], []
    seen = set()
    with lzma.open(str(base)+".inputs.xz","rt") as f:
        for line in f:
            signed, tag, hint = json.loads(line)
            if tag not in {"row","clash","path"}:
                raise ValueError("unexpected source")
            codes = [2*(abs(k)-1)+int(k>0) for k in signed]
            mask = sum(1<<k for k in set(codes))
            if mask not in seen:
                seen.add(mask)
                originals.append(codes)
                facts.append({"row": 4*hint, "clash": 1, "path": 4*hint+2}[tag])
    nbase = len(originals)
    nvars = 1+max(k//2 for c in originals for k in c)
    stream = words(lzma.decompress(Path(str(base)+".rup.xz").read_bytes()), b"CRUP1")
    rows, proofs = [], []
    used = set()
    for i in range(count):
        declared = take(stream)
        row = [take(stream) for _ in range(declared)]
        if any(k>=2*nvars for k in row):
            raise ValueError("learned literal out of bounds")
        size = take(stream)
        hints = [take(stream) for _ in range(size)]
        if not hints or any(j>=nbase+i for j in hints):
            raise ValueError("empty or non-prior hint")
        used.update(j for j in hints if j<nbase)
        rows.append(row)
        proofs.append(hints)
    ordered = sorted(used) + list(range(nbase,nbase+count))
    local = {j:i for i,j in enumerate(ordered)}
    return nvars, nbase, ordered, [originals[j] for j in sorted(used)]+rows, [[local[j] for j in hs] for hs in proofs], [facts[i] for i in sorted(used)]


def generate(source, directory, name, count, band, group):
    source.mkdir(parents=True,exist_ok=True)
    verified_hashes = {n: d for d, n in (line.split() for line in (HERE/"trivial_search_upper.sha256").read_text().splitlines())}
    for suffix in (".inputs.xz",".rup.xz"):
        filename=name+suffix
        if sha(directory/filename) != verified_hashes[filename]:
            raise ValueError(f"unexpected packet digest for {filename}")
    width_vars, nbase, ids, raw, proofs, facts = read_prefix(directory,name,count)
    index_name = "trivial_search_"+name
    (source/(index_name+".lean")).write_text(generate_index(name))
    first=len(raw)-count
    width=2*width_vars
    base=1<<(width-1).bit_length()
    radix=1<<(len(raw)*base).bit_length()
    literal_radix=base
    masks=[sum(1<<k for k in set(r)) for r in raw]
    blob=[]
    totals=0
    for i, hs in enumerate(proofs):
        D=masks[first+i]
        pairs=[]
        for j in hs[:-1]:
            rest=masks[j] & ~D
            if not rest or rest & (rest-1):
                raise ValueError(f"antecedent is not unit against target alone at {i}, {j}")
            pairs.append(j*base+rest.bit_length()-1)
        after=D
        for h in pairs: after |= 1 << ((h%base)^1)
        if masks[hs[-1]] & ~after: raise ValueError("uncovered conflict")
        if len(pairs)>=256: raise ValueError("too many unit antecedents")
        code=len(pairs)+256*sum(h*radix**k for k,h in enumerate(pairs))
        blob.append(f"⟨{hex(code)},{hs[-1]}⟩")
        totals += len(hs)
    def write(n,lines):
        (source/(n+".lean")).write_text("\n".join(lines)+"\n")
        return n

    sharp=source/"source-ids.json"
    sharp.write_text(json.dumps({"source":name,"input_sha256":sha(directory/(name+".inputs.xz")),
        "rup_sha256":sha(directory/(name+".rup.xz")),"original_base":nbase,"ids":ids},separators=(",",":"))+"\n")
    packed_raw=[]
    for xs in raw:
        if len(xs)>=65536: raise ValueError("too many literals")
        packed_raw.append(len(xs)+65536*sum(v*literal_radix**k for k,v in enumerate(xs)))
    pages=[sum(mask<<(width*k) for k,mask in enumerate(masks[j:j+PAGE])) for j in range(0,len(raw),PAGE)]
    mods=[]
    def shards(name, label, values, chunk, kind="Nat", default="0", render=hex):
        names,fields=[],[]
        for start in range(0,len(values),chunk):
            field=f"{label}{start//chunk}"
            fields.append(field)
            names.append(write(f"{name}{start//chunk}",["import BitRupFlatLanes",NS,
                *dictionary(field,values[start:start+chunk],kind,default,stringify=render),END]))
        mods.extend(names)
        expr=f"{fields[-1]} (j%{chunk})"
        for k in range(len(fields)-2,-1,-1):
            expr=f"if j < {(k+1)*chunk} then {fields[k]} (j%{chunk}) else "+expr
        return names,expr
    masks_mod,pages_at=shards("UpperMask","p",pages,64)
    raw_mod,codes_at=shards("UpperRaw","x",packed_raw,512)
    traces_mod,traces_at=shards("UpperHints","h",blob,256,"Nat × Nat","⟨0,0⟩",str)
    data=write("UpperFlatData",[*(f"import {m}" for m in masks_mod+raw_mod+traces_mod),NS,*OPTS,
        f"def payload (j : Nat) := {pages_at}",f"def rawCode (j : Nat) := {codes_at}",
        f"def localEntry (j : Nat) := {traces_at}",
        f"def entry (j : Nat) := localEntry (j-{first})",
        f"def raw (j : Nat) := let c := rawCode j; Lanes.digits {literal_radix} (c%65536) (c/65536)",
        f"def row := Lanes.table {width} {PAGE} payload",
        f"def link := Lanes.pageOK {width} {PAGE} (fun j => Sparse.bits (raw j)) payload",
        f"def band (start n : Nat) := FlatLanes.batch {width} {base} {radix} {len(raw)} row entry start n",
        END])
    mods.append(data)

    def join(prefix,test,intervals):
        decls=[]
        while len(intervals)>1:
            nxt=[]
            for k in range(0,len(intervals),2):
                start,n,x=intervals[k]
                if k+1==len(intervals):nxt.append(intervals[k]);continue
                split,m,y=intervals[k+1]
                if split != start+n:
                    raise ValueError("nonadjacent checked intervals")
                decl=f"{prefix}_{start}_{n+m}"
                decls.append(f"theorem {decl} : Lanes.segment {test} {start} {n+m} = true := "
                             f"Lanes.segment_join {test} {start} {n} {m} {x} {y}")
                nxt.append((start,n+m,decl))
            intervals=nxt
        return decls,intervals[0][2]
    links=[]
    intervals=[(j,min(4,len(pages)-j),f"link{j}") for j in range(0,len(pages),4)]
    for k in range(0,len(intervals),4):
        links.append(write(f"UpperLink{k//4:04}",[f"import {data}",NS,*OPTS,
            *(f"theorem {d} : Lanes.segment link {s} {n} = true := by decide +kernel"
              for s,n,d in intervals[k:k+4]),END]))
    joins, certified_pages=join("Links","link",intervals)
    mods.extend(links)
    numeric=[]
    intervals=[(first+j,min(band,count-j),f"check{j}") for j in range(0,count,band)]
    for k in range(0,len(intervals),group):
        numeric.append(write(f"UpperNum{k//group:04}",[f"import {data}",NS,*OPTS,
            *(f"theorem {d} : band {s} {n} = true := by decide +kernel"
              for s,n,d in intervals[k:k+group]),END]))
    mods.extend(numeric)
    total=len(raw)
    root=["theorem consequence (a : Nat → Bool)",
          f"    (initial : ∀ i < {first}, Sparse.Satisfies a (raw i)) :",
          f"    ∀ i < {total}, Sparse.Satisfies a (raw i) := by",
          f"  have linkAt (i : Nat) (hi : i<{total}) : row i = Sparse.bits (raw i) ∧ row i < 2^{width} := by",
          f"    have hp := Lanes.page_entry {width} {PAGE} (fun j => Sparse.bits (raw j)) payload (i/{PAGE}) (i%{PAGE})",
          f"      (by omega) (Lanes.segment_at link {len(pages)} _ {certified_pages} (by omega))",
          "    rw [Nat.div_add_mod'] at hp",
          "    refine ⟨hp.1,?_⟩",f"    change Lanes.digit {width} (i%{PAGE}) (payload (i/{PAGE})) < _",
          "    rw [hp.1]; exact hp.2",
          f"  have p{first} (j : Nat) (hj : j<{first}) : Sat a (row j) := by",
          "    rw [(linkAt j (by omega)).1,Sparse.sat_bits]; exact initial j hj"]
    for start,n,check in intervals:
        root.append(f"  have p{start+n} := FlatLanes.extend a {width} {base} {radix} {total} row entry {start} {n} "
                    f"(fun j hj => (linkAt j hj).2) p{start} {check}")
    root.extend(["  intro i hi",f"  have hit := p{total} i hi",
                 "  rw [(linkAt i hi).1,Sparse.sat_bits] at hit","  exact hit",
                 "#print axioms consequence"])
    mods.append(write("UpperFlatResult", [*(f"import {m}" for m in links+numeric),NS,*OPTS,*joins,*root,END]))
    selector_data=write("UpperSelectorData",[
        "import trivial_search_compact",f"import trivial_search_{name}","import TrivialMaskTables",f"import {data}",NS,
        f"open Census.TrivialCompact Census.TrivialMask Census.TrivialChain.{name}",*OPTS,
        *dictionary("factCode",facts),
        "def fact (j : Nat) : Hint := let k := factCode j; match k%4 with",
        "  | 0 => .row (k/4) | 1 => .clash | _ => .polygon (k/4)",
        "def validOriginal (j : Nat) := Census.TrivialCompact.check problem index (fun _ => 0) 0 (raw j) (fact j)",END])
    spans=[(k,min(3,first-k),f"source{k}") for k in range(0,first,3)]
    source_shards=[]
    for k in range(0,len(spans),3):
        source_shards.append(write(f"UpperSelector{k//3:04}",[f"import {selector_data}",NS,*OPTS,
            *(f"theorem {d} : Lanes.segment validOriginal {i} {n} = true := by decide +kernel"
              for i,n,d in spans[k:k+3]),END]))
    source_joins, verified=join("Sources","validOriginal",spans)
    selector_root=write("UpperSelectorConsequences",["import UpperFlatResult",*(f"import {m}" for m in source_shards),NS,
        f"open Census.TrivialCompact Census.TrivialMask Census.TrivialChain.{name}",*OPTS,*source_joins,
        f"theorem fullSelectors (ids : List Nat) (sol : ids ∈ fullSolutions problem) :",
        f"    ∀ i < {total}, Sparse.Satisfies (Census.TrivialMask.mask ids).testBit (raw i) := by",
        "  apply consequence","  intro i hi",
        f"  exact clause_sound problem cleanOptions good_{name} index indexed (fun _ => 0) 0 ids sol",
        f"    (fun b hb => by omega) (raw i) (fact i) (Lanes.segment_at validOriginal {first} i {verified} hi)",
        "#print axioms fullSelectors",END])
    print(f"{first} true source clauses; {count} contiguous learned clauses; {totals} original unit/conflict references; {len(mods)} modules",flush=True)
    selector_modules = [selector_data,*source_shards,selector_root]
    artifacts = [index_name+".lean","source-ids.json"] + [m+".lean" for m in mods+selector_modules]
    manifest = source/"generated.sha256"
    manifest.write_text("".join(f"{sha(source/f)}  {f}\n" for f in sorted(artifacts)))
    print(f"Generated artifact manifest SHA-256 {sha(manifest)}",flush=True)
    return mods, numeric, selector_modules


def compile_selectors(output, name, lean, modules, prebuilt=()):
    from dead_options_replay import order
    out=output/"olean"
    seen=set()
    for module in ("trivial_search_compact","TrivialMaskTables","trivial_search_rules","Tables"):
        for dependency, path in order(module):
            if dependency in seen:
                continue
            seen.add(dependency)
            if not any((p/(dependency+".olean")).is_file() for p in (out,*prebuilt)):
                build(lean,path,out,1120,prebuilt)
    index_name = "trivial_search_"+name
    build(lean,output/(index_name+".lean"),out,1120,prebuilt)
    for module in modules:
        build(lean,output/(module+".lean"),out,1120,prebuilt)


def source_inventory(directory, name):
    """Enumerate local generator and Lean dependencies, including pinned packet bytes."""
    from dead_options_replay import order
    files = {HERE/"lean-toolchain", HERE/"trivial_search_upper.sha256",
             directory/(name+".inputs.xz"), directory/(name+".rup.xz")}
    for module in ("BitRupFlatLanes","trivial_search_compact","TrivialMaskTables","trivial_search_rules","Tables"):
        files.update(path for _,path in order(module))
    pending = [Path(__file__).resolve(), HERE/"dead_options_replay.py"]
    while pending:
        path = pending.pop()
        if path in files:
            continue
        files.add(path)
        for node in ast.walk(ast.parse(path.read_text())):
            if isinstance(node,ast.ImportFrom) and node.module:
                imports = [node.module]
            elif isinstance(node,ast.Import):
                imports = [alias.name for alias in node.names]
            else:
                continue
            for module in imports:
                candidate = HERE/(module.replace(".", "/")+".py")
                if candidate.is_file() and candidate not in files:
                    pending.append(candidate)
    packet_paths = {directory / (name + ext) for ext in (".inputs.xz", ".rup.xz")}
    def label(path):
        if path in packet_paths:
            return "upper-packet/" + path.name
        return str(path.relative_to(HERE))
    for path in sorted(files, key=label):
        print(f"{sha(path)}  {label(path)}")


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("output",type=Path)
    p.add_argument("--directory",type=Path,default=HERE/"trivial_search_upper_packet")
    p.add_argument("--name",choices=("p2_5","p1_4"),default="p2_5")
    p.add_argument("--count",type=int,default=1024)
    p.add_argument("--band",type=int,default=8)
    p.add_argument("--group",type=int,default=4)
    p.add_argument("--build",action="store_true")
    p.add_argument("--lean",type=Path,default=HERE.parent/"lean-4.24.0-linux"/"bin"/"lean")
    p.add_argument("--selectors",action="store_true",help="also prove the original signed inputs for every full selector")
    p.add_argument("--prebuilt",type=Path,action="append",default=[],help="reuse checked selector dependencies from this directory")
    p.add_argument("--sources",action="store_true",help="print the local source and compressed packet inventory")
    a=p.parse_args()
    if a.sources:
        source_inventory(a.directory.resolve(),a.name)
        raise SystemExit(0)
    if a.count<=0 or a.band<=0 or a.group<=0:p.error("expected a positive prefix and batch sizes")
    modules,numeric,selector_modules=generate(a.output,a.directory,a.name,a.count,a.band,a.group)
    if a.build:
        start=time.monotonic();peak=0; numeric_time=0
        sources=[(HERE,k) for k in ("BitRup","BitRupSparse","BitRupLanes","BitRupFlatLanes")]
        for d,k in sources+[(a.output,m) for m in modules]:
            t=time.monotonic()
            peak=max(peak,build(a.lean,d/(k+".lean"),a.output/"olean",1120))
            if k in numeric:numeric_time+=time.monotonic()-t
        print(f"Clean prefix proof: {time.monotonic()-start:.2f}s; numeric batches: {numeric_time:.2f}s; peak {peak} KiB")
        if a.selectors:
            compile_selectors(a.output,a.name,a.lean,selector_modules,a.prebuilt)
