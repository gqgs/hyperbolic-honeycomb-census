"""Emit a kernel proof removing one entire original adjacent-cap root branch.

The untrusted packet is a minimized RUP proposal. Lean checks every geometric
premise and every propagation against the signed literals. The sole assumption
is that original chart 0 occurs. No positive-root data or blockers are read.
"""
import argparse
import json
import lzma
import os
import shutil
import subprocess
import time
from pathlib import Path

from bit_rup_coprime import dictionary

HERE = Path(__file__).resolve().parent
NS = "namespace Census.P14RootZero"
END = "end Census.P14RootZero"
OPTIONS = ["set_option maxHeartbeats 0", "set_option maxRecDepth 120000"]
OPEN = ["open TrivialMask TrivialCompact TrivialChain.p1_4 BitRup BitRup.Sparse"]
DATA = "P14RootZeroData"
NUM = "P14RootZeroChecks"


def generation(out):
    bundle = json.loads(lzma.decompress((HERE / "p14_root_zero_packet.json.xz").read_bytes()))
    initial, learned = bundle["initial"], bundle["learned"]
    n, total = len(initial), len(initial) + len(learned)
    signed = [a for a, _, _ in initial] + [a for a, _ in learned]
    encode = lambda i: 2*(abs(i)-1)+int(i>0)
    rows = [[encode(k) for k in c] for c in signed]
    lit = lambda xs: "[" + ",".join(map(str, xs)) + "]"
    hints = []
    for j, (c, path) in enumerate(learned, n):
        dead = set(rows[j])
        units = []
        for ref in path:
            if ref >= j:
                raise ValueError("forward RUP reference")
            rem = set(rows[ref])-dead
            if len(rem)==0:
                conflict = ref
                break
            if len(rem)!=1:
                raise ValueError("antecedent is not unit")
            u, = rem
            units.append(1024*ref+u)
            dead.add(u^1)
        else:
            raise ValueError("missing RUP conflict")
        hints.append(f"⟨{lit(units)},{conflict}⟩")
    geo = sum(f[1] not in ("known","assume") for f in initial)
    if any(r[1] != "known" for r in initial[geo:-1]) or initial[-1][1]!="assume":
        raise ValueError("source clause order")
    codes = [4*x+{"row":0,"clash":1,"path":2,"known":3,"assume":3}[kind] for _,kind,x in initial]
    data = ["import DeadOptionsP14", "import DeadOptionsRup", "import BitRupLanes", "",NS,*OPEN,*OPTIONS]
    data += dictionary("raw", rows, "List Nat", "[]", lit)
    data += dictionary("hints", hints, "BitRup.Step", "⟨[],0⟩")
    data += dictionary("facts", codes)
    data += [
        "def hint (j : Nat) : Hint := match facts j % 4 with",
        "  | 0 => .row (facts j/4) | 1 => .clash | _ => .polygon (facts j/4)",
        f"def sourceOK (j : Nat) := if j < {geo} then",
        "  check p1_4 index (fun _ => 0) 0 (raw j) (hint j)",
        f"  else if j < {n-1} then",
        "    decide (facts j/4 ∈ DeadOptions.P14.options ∧ raw j = [2*(facts j/4)])",
        "  else decide (raw j = [1])",
        f"def numeric (j : Nat) := Sparse.pass raw 1024 ({n}+j) (hints j)",
        END]
    modules = []
    def write(name,lines):
        (out / (name + ".lean")).write_text("\n".join(lines)+"\n")
        modules.append(name)
    write(DATA,data)
    joins=[]
    imports=[]
    for kind, count, length in [("sourceOK",n,4),("numeric",total-n,4)]:
        defs = []
        for i in range(0,count,length):
            size = min(length,count-i)
            tag = f"{kind}{i}"
            defs.append((i,size,tag))
        for group in range(0,len(defs),64):
            name = NUM + ("S" if kind=="sourceOK" else "R") + str(group//64)
            write(name,[f"import {DATA}",NS,*OPEN,*OPTIONS,
                       *[f"theorem {t} : Lanes.segment {kind} {i} {n} = true := by decide +kernel"
                         for i,n,t in defs[group:group+64]],END])
            imports.append(name)
        while len(defs)>1:
            new=[]
            for j in range(0,len(defs),2):
                i,n1,t1=defs[j]
                if j+1==len(defs):
                    new.append(defs[j]);continue
                _,n2,t2=defs[j+1]
                tag=f"{kind}_{i}_{n1+n2}"
                joins.append(f"private theorem {tag} : Lanes.segment {kind} {i} {n1+n2}=true := Lanes.segment_join {kind} {i} {n1} {n2} {t1} {t2}")
                new.append((i,n1+n2,tag))
            defs=new
        joins.append(f"theorem {kind}All : Lanes.segment {kind} 0 {count} = true := {defs[0][2]}")
    write("P14RootZeroJoin",[*(f"import {m}" for m in imports),NS,*OPEN,*OPTIONS,*joins,END])
    final = ["import P14RootZeroJoin",NS,*OPEN,*OPTIONS,"set_option maxHeartbeats 50000",
        "theorem excludes {ids : List Nat} (sol : ids ∈ fullSolutions p1_4) : 0 ∉ ids := by",
        "  intro yes",
        f"  have source (j : Nat) (hj : j < {n}) : Satisfies (mask ids).testBit (raw j) := by",
        f"    have cert := Lanes.segment_at sourceOK {n} j sourceOKAll hj",
        f"    by_cases base : j < {geo}",
        "    · exact DeadOptions.geometric cleanOptions good_p1_4 index indexed (raw j) (hint j) (by simpa only [sourceOK,if_pos base] using cert) sol",
        f"    · by_cases old : j < {n-1}",
        "      · simp only [sourceOK,if_neg base,if_pos old,decide_eq_true_eq] at cert",
        "        rw [cert.2]; exact DeadOptions.single_clause (DeadOptions.P14.excluded sol _ cert.1)",
        "      · simp only [sourceOK,if_neg base,if_neg old,decide_eq_true_eq] at cert",
        "        rw [cert]; exact ⟨1,by decide,by change (mask ids).testBit 0=true; rw [bit_mask]; exact decide_eq_true yes⟩",
        f"  have verify (j : Nat) (lo : {n} ≤ j) (hi : j < {total}) : Sparse.pass raw 1024 j (hints (j-{n}))=true := by",
        f"    have x := Lanes.segment_at numeric {total-n} (j-{n}) numericAll (by omega)",
        f"    simpa only [numeric,Nat.add_sub_of_le lo] using x",
        f"  have last := Sparse.replay (mask ids).testBit raw 1024 {n} {total} (fun i => hints (i-{n})) source verify {total-1} (by decide)",
        f"  rw [show raw {total-1}=[] from by decide +kernel] at last",
        "  exact DeadOptions.empty last",
        "theorem emptyBranch : count p1_4 1 = 0 := by",
        "  apply zero_of",
        "  intro ids hs",
        "  have hit := (below_iff _ _).mp hs.2 0 (by decide)",
        "  exact excludes hs.1 (by simpa only [bit_mask,decide_eq_true_eq] using hit)",
        "private theorem decompose {p : Problem} (good : Good p) (hr : [0,1,2,3]∈p.rows) (dead : count p 1=0) :",
        "    (fullSolutions p).length = count p 2 + count p 4 + count p 8 := by",
        "  calc (fullSolutions p).length = count p 0 := (root p).symm",
        "       _ = count p 1 + (count p 2 + (count p 4 + (count p 8 + 0))) := split_count p good 0 _ hr",
        "       _ = _ := by rw [dead]; omega",
        "theorem root_decomposition : (fullSolutions p1_4).length = count p1_4 2 + count p1_4 4 + count p1_4 8 :=",
        "  decompose good_p1_4 (List.mem_of_getElem? (show p1_4.rows[0]? = some [0,1,2,3] from by decide +kernel)) emptyBranch",
        "#print axioms excludes","#print axioms root_decomposition",END]
    write("P14RootZero",final)
    return modules


def replay(out, modules, lean, prebuilt):
    """Use the pinned Lean and previously checked original-selector dependencies."""
    deps = [out.resolve(), *(d.resolve() for d in prebuilt)]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, deps)))
    binary = shutil.which(lean)
    if binary is None:
        raise FileNotFoundError(f"Lean executable not found: {lean}")
    binary = str(Path(binary).resolve())
    version = subprocess.check_output([binary, "--version"], text=True)
    if "version 4.24.0," not in version:
        raise ValueError(f"expected pinned Lean 4.24.0, got {version.strip()}")
    # Some older caches contain an earlier, smaller BitRupLanes interface.
    # Rebuild the source used by this release so the segment proof is reproducible.
    shutil.copyfile(HERE/"BitRupLanes.lean", out/"BitRupLanes.lean")
    for name in ["BitRupLanes", *modules]:
        start = time.monotonic()
        subprocess.run([binary, "-DElab.async=false", "-j", "1", "-s", "49152",
                        "-o", name+".olean", name+".lean"], env=env, cwd=out, check=True)
        print(f"{name} verified in {time.monotonic()-start:.2f}s", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--build", action="store_true")
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--prebuilt", type=Path, action="append", default=[],
                        help="previously checked original-selector .olean directory")
    args = parser.parse_args()
    args.output.mkdir(parents=True,exist_ok=True)
    if args.output.resolve() == HERE:
        parser.error("choose a separate output directory")
    modules = generation(args.output)
    if args.build:
        replay(args.output, modules, args.lean, args.prebuilt)
    else:
        print("\n".join(modules))
