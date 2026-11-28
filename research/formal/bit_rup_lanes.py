"""Kernel-check packed RUP lanes against the two released p2_5 branch traces.

The only archive input is the existing conditional packet. Each signed row
is tied to one masked lane by a checked projection from an eight-row page.
"""
import argparse
import json
import lzma
import time
from pathlib import Path

from bit_rup_branch import build
from bit_rup_chunks import from_rows
from bit_rup_coprime import dictionary
from bit_rup_slice import sha

HERE = Path(__file__).resolve().parent
NAMES = {"pair": "BitRupP25Branch", "single": "BitRupP25Option314"}
PAGE = 8
WINDOW = 8
NS = "namespace Census.BitRup.LanesBench"
END = "end Census.BitRup.LanesBench"
OPTS = ["set_option maxRecDepth 150000", "set_option maxHeartbeats 0"]


def package(directory, case_name):
    directory.mkdir(parents=True, exist_ok=True)
    names = []
    def write(name, lines):
        (directory/(name+".lean")).write_text("\n".join(lines)+"\n")
        names.append(name)
        return name

    doc = json.loads(lzma.decompress((HERE/"trivial_search_packet.json.xz").read_bytes()))
    name = NAMES[case_name]
    case, = [c for c in doc["cases"] if c["name"] == name]
    original = {i: row for i, _, row, _ in case["initial"]}
    learned = {i: (row, hints) for i, row, hints in case["derived"]}
    ids = sorted(original) + sorted(learned)
    local = {i: j for j, i in enumerate(ids)}
    raw = [original[i] if i in original else learned[i][0] for i in ids]
    masks = [sum(1 << k for k in {2*(abs(x)-1)+int(x>0) for x in row}) for row in raw]
    first, stop = len(original), len(masks)
    width = 2*case["variables"]
    base = 1 << (width-1).bit_length()
    radix = 1 << (stop*base).bit_length()
    tag = "Lane" + case_name.capitalize()

    # Reconstitute only the immutable signed rows. No earlier RUP theorem
    # enters the packed proof. Check the existing independent source manifest.
    source = from_rows(case["variables"], original, learned, case["target"], name,
                       8, True, case["input_sha256"], case["trace_sha256"])
    preamble = source.split("private theorem start",1)[0]
    raw_module = name+"Data"
    write(raw_module, [preamble[:preamble.rfind("\n")],f"end Census.BitRup.{name}"])
    manifest = {n: h for h, n in (l.split() for l in
                (HERE/"trivial_search_packet.sha256").read_text().splitlines())}
    path = directory/(raw_module+".lean")
    if sha(path) != manifest[path.name]:
        raise ValueError("canonical signed-row source has changed")

    pages = [sum(mask << (width*j) for j, mask in enumerate(masks[i:i+PAGE]))
             for i in range(0,stop,PAGE)]
    shards = []
    branches = []
    for j in range(0,len(pages),80):
        field = f"payload{j//80}"
        branches.append(field)
        shards.append(write(f"{tag}Dict{j//80}", ["import BitRupLanes", NS, *OPTS,
            *dictionary(field,pages[j:j+80],stringify=hex), END]))
    lookup = branches[-1] + " (p%80)"
    for k in range(len(branches)-2,-1,-1):
        lookup = f"if p < {(k+1)*80} then {branches[k]} (p%80) else " + lookup

    def packet(units):
        return len(units)+256*sum(v*radix**j for j,v in enumerate(units))

    data = []
    for ordinal in sorted(learned):
        dead = masks[local[ordinal]]
        pending, blocks = [], []
        for prior in learned[ordinal][1]:
            if prior >= ordinal:
                raise ValueError("non-prior antecedent")
            remainder = masks[local[prior]] & ~dead
            if remainder == 0:
                final = local[prior]
                break
            if remainder & (remainder-1):
                raise ValueError(f"antecedent {prior} is not unit")
            u = remainder.bit_length()-1
            if dead & (1 << (u^1)):
                continue
            dead |= 1 << (u^1)
            pending.append(local[prior]*base + u)
            if len(pending) == WINDOW:
                blocks.append(packet(pending))
                pending = []
        else:
            raise ValueError("missing conflicting antecedent")
        if pending:
            blocks.append(packet(pending))
        data.append("⟨["+ ",".join(map(hex, blocks)) + f"],{final}⟩")

    tab = write(tag+"Data", [*(f"import {m}" for m in shards), NS, *OPTS,
        f"def payload (p : Nat) := {lookup}",
        f"def row := Lanes.table {width} {PAGE} payload",
        *dictionary("entry",data,"List Nat × Nat","⟨[],0⟩",size=8),
        f"def testRow := Lanes.rowTest {width} {base} {first} {radix} row entry", END])

    def chunk_checks(prefix, test, n, span, per_file, dependency):
        intervals = [(i,min(span,n-i),f"{prefix}{i}") for i in range(0,n,span)]
        parts = []
        for k in range(0,len(intervals),per_file):
            decls = [f"theorem {decl} : Lanes.segment {test} {j} {size} = true := by decide +kernel"
                     for j,size,decl in intervals[k:k+per_file]]
            parts.append(write(f"{tag}{prefix}{k//per_file:04}", [f"import {dependency}",NS,*OPTS,*decls,END]))
        return parts, intervals

    def joins(prefix,test,intervals):
        decls = []
        while len(intervals)>1:
            merged = []
            for k in range(0,len(intervals),2):
                a, n, x = intervals[k]
                if k+1 == len(intervals):
                    merged.append(intervals[k])
                    continue
                b, m, y = intervals[k+1]
                if b != a+n:
                    raise ValueError("nonadjacent proof intervals")
                d = f"{prefix}_{a}_{n+m}"
                decls.append(f"theorem {d} : Lanes.segment {test} {a} {n+m} = true := "
                             f"Lanes.segment_join {test} {a} {n} {m} {x} {y}")
                merged.append((a,n+m,d))
            intervals = merged
        return decls,intervals[0][2]

    nums, intervals = chunk_checks("N","testRow",len(learned),8,1,tab)
    njoins, n_ok = joins("N","testRow",intervals)
    setup = write(tag+"LinkData", [f"import {tab}",f"import {raw_module}",NS,
        f"def raw := Census.BitRup.{name}.row",
        f"def link := Lanes.pageOK {width} {PAGE} (fun i => Sparse.bits (raw i)) payload",END])
    links, intervals = chunk_checks("L","link",len(pages),4,4,setup)
    ljoins, l_ok = joins("L","link",intervals)
    write(tag+"Independent", [*(f"import {m}" for m in links+nums),NS,*OPTS,*ljoins,*njoins,
        f"theorem contradiction (a : Nat → Bool) (inputs : ∀ i < {first}, Sparse.Satisfies a (raw i)) : False := by",
        f"  apply Lanes.refutation raw payload entry {width} {base} {radix} {PAGE} {len(pages)} {first} {stop} "
        "(by decide) (by decide) (by decide) _ _ rfl a inputs",
        f"  · exact fun j hj => Lanes.segment_at link _ _ {l_ok} hj",
        f"  · exact fun j hj => Lanes.segment_at testRow _ _ {n_ok} hj",
        "#print axioms contradiction",END])

    # A controlled comparison changes only the propagation computation.
    # Both variants use the identical packed input rows, units and local IDs.
    before = len(names)
    scalar = write(tag+"ScalarData", [f"import {tab}",NS,
        f"def scalar (j : Nat) := let s := entry j; BitRup.check row {base.bit_length()-1} "
        f"({first}+j) (row ({first}+j)) (s.1.flatMap (fun h => Lanes.digits {radix} (h%256) (h/256))) s.2",END])
    chunk_checks("S","scalar",len(learned),8,1,scalar)
    return names[:before],names[before:]


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("output",type=Path)
    p.add_argument("--case",choices=tuple(NAMES),default="pair")
    p.add_argument("--build",action="store_true")
    p.add_argument("--scalar-control",action="store_true",help="also run the scalar timing control")
    p.add_argument("--lean",type=Path,default=HERE.parent/"lean-4.24.0-linux"/"bin"/"lean")
    a=p.parse_args()
    mods, scalar = package(a.output,a.case)
    print(f"Generated {len(mods)} proof modules and {len(scalar)} optional control modules",flush=True)
    if a.build:
        out=a.output/"olean"
        start=time.monotonic()
        top=0
        for path,n in ([(HERE,n) for n in ("BitRup","BitRupSparse","BitRupLanes")]+[(a.output,n) for n in mods]):
            top=max(top,build(a.lean,path/(n+".lean"),out,1120))
        print(f"Checked the full packed branch in {time.monotonic()-start:.2f}s; peak {top} KiB",flush=True)
        if a.scalar_control:
            start=time.monotonic()
            for n in scalar:
                build(a.lean,a.output/(n+".lean"),out,1120)
            print(f"Scalar numeric control took {time.monotonic()-start:.2f}s",flush=True)
