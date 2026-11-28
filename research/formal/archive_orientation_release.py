"""Build the orientation certificate for the original 10,242 tagged markings.

Use --prebuilt repeatedly for the pinned endpoint, archive and positive
release object directories. Run via lake env for the pinned mathlib paths.
The proof generator reads the original finite tables and the archive. Lean
checks the generated observations, arithmetic and physical conclusions.
"""
import argparse
import ast
import os
from pathlib import Path
import re
import shutil
import subprocess
import time

from archive_orientation import full
from archive_positive import tree
from three_cap_positive import table_data

HERE = Path(__file__).resolve().parent
SOURCES = ["ArchiveOrientationInput", "ArchiveOrientationBlocks", "ArchiveOrientation",
           "ArchiveOrientationSound", "ArchiveOrientationTotals", "ArchiveOrientationCoherence"]
SETTINGS = ["set_option maxHeartbeats 0", "set_option maxRecDepth 160000",
            "set_option exponentiation.threshold 4096"]


def literal(x):
    return str(x).replace(" ", "").replace("(", "[").replace(")", "]")


def case_sources(record, runtime, save):
    name = record["name"]
    suffix = name[1:]
    code = "O" + suffix.replace("_", "H")
    space = "Census.ArchiveParity." + code
    prefix = "ArchiveParity" + code
    heading = ["namespace " + space, "open Archive ArchiveOrientation ArchiveOrientationInput TrivialMask",
               *SETTINGS]
    end = ["end " + space]
    bad = "badG" + suffix
    xs = "m" + suffix
    base = prefix + "Base"
    imports = [f"import Register.G{suffix}", "import Tables", "import ArchiveOrientationBlocks"]
    if record["odd"] is not None:
        w = literal(list(record["odd"]))
        save(base, imports + heading + [f"def word : Word := {w}",
             f"theorem odd : oddWord {name} word=true := by decide +kernel",
             f"theorem nonzero : {xs}.all (fun m => ({bad} &&& m)!=0)=true := by decide +kernel"] + end)
        return base

    n, *_, options = table_data(name)
    bits = record["colors"]
    packed = 0
    for i, (d, v) in enumerate(options):
        if record["bad"] >> i & 1:
            x = next(x for x in range(n) if d >> x & 1 and
                     ((bits >> x ^ bits >> ((v >> (9*x)) % 512)) & 1) == 0)
            packed |= x << (9*i)
    rows = [f"def hdr : Header := ⟨{bits},{bad},{packed},{literal(record['tests'])},{literal(record['anchors'])}⟩",
            f"theorem static : staticOK {name} hdr=true := by decide +kernel"]
    if name in {"p0_5","p1_4","p2_5"}:
        imports.append("import trivial_search_"+name)
        rows.append(f"theorem clean : PositiveSearch.clean {name}=true := TrivialChain.{name}.cleanOptions")
    else:
        rows.append(f"theorem clean : PositiveSearch.clean {name}=true := by decide +kernel")
    save(base, imports + heading + rows + end)

    positives = dict(record["witness"])
    blocks = re.findall(r"^def ("+xs+r"b\d+) : List Nat := (\[.*\])$", runtime, re.M)
    names = []
    proofs = []
    for start in range(0, len(blocks), 8):
        declarations = []
        for j, (ident, raw) in enumerate(blocks[start:start+8], start):
            entries = []
            for mask in ast.literal_eval(raw):
                if mask in positives:
                    ids = [i for i in range(mask.bit_length()) if mask >> i & 1]
                    words = [list(w) for w in positives[mask]]
                    entries.append(f"⟨{literal(ids)},{literal(words)}⟩")
            declarations += [f"private def e{j} : List Entry := ["+",".join(entries)+"]",
                f"theorem b{j} : Covered {name} hdr {ident} := block e{j} (by decide +kernel) (by decide +kernel)"]
            proofs.append(f"b{j}")
        module = f"{prefix}B{start:03}"
        names.append(module)
        save(module, [f"import {base}", *heading, *declarations, *end])
    joined = prefix + "Joined"
    proof = tree(proofs, lambda a,b: f"(ArchiveOrientation.join {a} {b})")
    save(joined, [*(f"import {m}" for m in names), *heading,
         f"theorem covered : Covered {name} hdr {xs} := {proof}", *end])
    return joined


def generate(out):
    out.mkdir(parents=True, exist_ok=True)
    order = []
    for n in SOURCES:
        shutil.copyfile(HERE/(n+".lean"), out/(n+".lean"))
        order.append(n)
    def save(name, lines):
        (out/(name+".lean")).write_text("\n".join(lines)+"\n")
        order.append(name)
    cases = full()
    runtime = (HERE/"RuntimeData.lean").read_text()
    exact = []
    rows = []
    for data in cases:
        name = data["name"]
        suffix = name[1:]
        prefix = "O"+suffix.replace("_","H")
        space = "ArchiveParity."+prefix
        module = case_sources(data, runtime, save)
        match = "ArchiveMatchP" + suffix.replace("_","")
        geom = "ArchiveParity" + prefix + "Count"
        imports = ["import "+module, "import ArchiveOrientationTotals"]
        lines = ["namespace Census."+space,
                 "open Archive ArchiveOrientation TrivialMask EndpointRegister", *SETTINGS]
        if data["odd"] is None:
            imports.append("import "+match+"Geometry")
            proof = f"fun m hm => realized_iff {match}.supplied ⟨0,by decide⟩ static clean {match}.recorded covered hm"
        else:
            proof = "odd_classified word odd nonzero"
        lines += [f"theorem classification : ∀ m∈m{suffix}, RealPreserving {name} m ↔ badG{suffix} &&& m=0 := {proof}",
                  f"theorem counted : orientationCount {name} m{suffix}=chiralCount badG{suffix} m{suffix} := count_of_classified classification",
                  "#print axioms counted", "end Census."+space]
        exact.append(geom)
        # The generic geometry only enters after the row certificates.
        rows.append((geom, imports+lines))
    for mod, lines in rows:
        save(mod, lines)
    clauses = []
    quantities = []
    rewrites = []
    for data in cases:
        name = data["name"]
        suffix = name[1:]
        link, subgroup = map(int,suffix.split("_"))
        clauses.append(f"  | {link*16+subgroup} => RealPreserving {name} row.2")
        quantities.append(f"orientationCount {name} m{suffix}")
        rewrites.append("ArchiveParity.O"+suffix.replace("_","H")+".counted")
    save("ArchivePreservingCensus", [*(f"import {m}" for m in exact), "import RegisterTotals",
         "import ArchiveOrientationCoherence", "namespace Census.ArchiveOrientation", "open Archive", *SETTINGS,
         "def preservingRecord (row : Nat × Nat) : Prop := match row.1 with", *clauses, "  | _ => False",
         "theorem actual_sum : "+" + ".join(quantities)+" = 370 := by",
         "  rw ["+",".join(rewrites)+"]", "  exact registeredParity",
         "theorem archive_orientation : letI := Classical.propDecidable; records.countP (fun row => decide (preservingRecord row))=370 := by",
         "  classical", "  simp only [records,List.countP_append,List.countP_map]",
         "  simpa only [Nat.add_assoc] using actual_sum",
         "private theorem complement {α : Type} (xs : List α) (f : α → Bool)",
         "    (size : xs.length=10242) (pos : xs.countP f=370) : xs.countP (fun x => !(f x))=9872 := by",
         "  have total := List.length_eq_countP_add_countP f (l:=xs)",
         "  have agree : xs.countP (fun x => ¬ f x)=xs.countP (fun x => !(f x)) := by",
         "    apply List.countP_congr", "    intro x _", "    cases f x <;> decide",
         "  rw [size,pos,agree] at total", "  omega",
         "theorem archive_complement : letI := Classical.propDecidable; records.countP (fun row => !(decide (preservingRecord row)))=9872 := by",
         "  classical", "  exact complement _ _ recordsLength archive_orientation",
         "#print axioms archive_orientation", "#print axioms archive_complement", "end Census.ArchiveOrientation"])
    name = "ArchiveOrientationRecord"
    shutil.copyfile(HERE/(name+".lean"), out/(name+".lean"))
    order.append(name)
    (out/"replay.modules").write_text("\n".join(order)+"\n")
    return order


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--prebuilt", type=Path, action="append", default=[])
    parser.add_argument("--build", action="store_true")
    args = parser.parse_args()
    out = args.out.resolve()
    if out == HERE:
        parser.error("select a fresh output directory")
    names = generate(out)
    if args.build:
        binary = Path(shutil.which(args.lean) or args.lean).resolve()
        version = subprocess.check_output([str(binary),"--version"],text=True)
        if "version 4.24.0," not in version:
            parser.error("expected pinned Lean 4.24.0")
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(out),*(str(d.resolve()) for d in args.prebuilt),
                   *(d for d in os.getenv("LEAN_PATH","").split(os.pathsep) if d)]))
        for name in names:
            start=time.monotonic()
            result=subprocess.run([str(binary),"-DElab.async=false","-j1","-s","49152","-o",name+".olean",name+".lean"],
                           cwd=out,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
            print(name,round(time.monotonic()-start,2),result.stdout.strip(),flush=True)
            if result.returncode or any(x in result.stdout for x in ["sorryAx","Lean.trustCompiler","Lean.ofReduceBool"]):
                raise ValueError(name+" did not verify")
