"""Check compact original one-cap polygon lookups in pinned Lean 4.24.0."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import shutil

from coverage_columns_release import compile_modules
from p05_chart1_reduction import environment
from p14_direct_subtrees import pages
from p25_original_check import joined
from p25_sparse_final import BASE
from three_cap_positive import table_data

HERE = Path(__file__).resolve().parent
FIELDS = ["dom", "val", "indx"]
HEADER = """import BitRupLanes
import trivial_search_p0_5
namespace Census.P05FastPaths
open TrivialMask PositiveSearch TrivialChain TrivialChain.p0_5
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
set_option exponentiation.threshold 8192
"""

def write(out, module, source):
    path = out / (module + ".lean")
    if not path.exists() or path.read_text() != source:
        path.write_text(source)


def generate(out):
    out.mkdir(parents=True, exist_ok=True)
    options = table_data("p0_5")[-1]
    original = (HERE / "trivial_search_p0_5.lean").read_text()
    table = original.split("def entries", 1)[1].split("def ", 1)[0]
    index_words = [int(z, 16) for z in re.findall(r"0x[0-9a-fA-F]+", table)]
    if len(options) != 528 or len(index_words) != 336:
        raise ValueError("unexpected original one-cap table shape")
    values = [[d for d, _ in options], [v for _, v in options], index_words]
    modules = []
    for field, words in zip(FIELDS, values, strict=True):
        body = []
        pages(body, field, words)
        module = "P05FastField" + field
        write(out, module, HEADER + "\n".join(body) + "\nend Census.P05FastPaths\n")
        modules.append(module)
    data = ["import " + m for m in modules] + [HEADER, """
def optCheck (i : Nat) := match problem.options[i]? with
  | some v => v.domain == dom i && v.value == val i
  | none => false
def idxCheck (i : Nat) := indx i == (entries[i/16]!).getD (i%16) 0
def opt (i : Nat) : Option Side :=
  if i<528 then some ⟨dom i, val i⟩ else problem.options[i]?
"""]
    for test, size in [("optCheck", 528), ("idxCheck", 336)]:
        spans = []
        for i in range(0, size, 8):
            name = f"{test}At{i}"
            width = min(8, size-i)
            data.append(f"private theorem {name} : BitRup.Lanes.segment {test} {i} {width} = true := by decide +kernel")
            spans.append((i, width, name))
        data.append("open BitRup.Lanes")
        lines, root = joined(test, spans, test+"Span")
        data.extend(lines)
        data.append(f"theorem {test}_all (i : Nat) (h : i<{size}) : {test} i = true := segment_at {test} {size} i {root} h")
    data.append("""theorem opt_eq (i : Nat) : opt i=problem.options[i]? := by
  by_cases h : i < 528
  · have v := optCheck_all i h
    cases e : problem.options[i]? with
    | none => simp [optCheck,e] at v
    | some s =>
      cases s with
      | mk d x =>
        obtain ⟨a,b⟩ : d=dom i ∧ x=val i := by simpa only [optCheck,e,Bool.and_eq_true,beq_iff_eq] using v
        simp only [opt,if_pos h,a,b]
  · simp only [opt,if_neg h]
def indexQ (x z : Nat) : Option Nat :=
  if x<336 then
    let v:=(indx x / 2^(10*z))%1024
    if v=0 then none else some (v-1)
  else index x z
theorem indexQ_eq (x z : Nat) : indexQ x z=index x z := by
  by_cases h : x<336
  · have eq := beq_iff_eq.mp (idxCheck_all x h)
    simp only [indexQ,if_pos h,index,readIndex,Nat.shiftRight_eq_div_pow,eq]
  · simp only [indexQ,if_neg h]
end Census.P05FastPaths
""")
    write(out, "P05FastPathData", "\n".join(data))
    modules.append("P05FastPathData")
    return modules


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path)
    parser.add_argument("--dependency", action="append", type=Path, default=[])
    parser.add_argument("--lean", default=str(HERE.parent/"lean-4.24.0-linux/bin/lean"))
    parser.add_argument("--geometry-only", action="store_true")
    parser.add_argument("--benchmark-four", type=Path, metavar="CHECKED_FOUR_DIRECTORY")
    args = parser.parse_args()
    if args.geometry_only and args.benchmark_four:
        parser.error("the optional benchmark requires the chart-3 wrapper")
    out = args.work.resolve()
    if out == HERE or HERE.is_relative_to(out):
        parser.error("choose a dedicated work directory")
    modules = generate(out)
    for name in ["P05FastGeometry"] + ([] if args.geometry_only else ["P05FastPaths"]):
        write(out, name, (HERE/(name+".lean")).read_text())
        modules.append(name)
    manifest = "\n".join(f"{sha256((out/(m+'.lean')).read_bytes()).hexdigest()}  {m}.lean" for m in modules)+"\n"
    (out/"fast-paths.sha256").write_text(manifest)
    print("source manifest", sha256(manifest.encode()).hexdigest(), flush=True)
    os.environ["LEAN_PATH"] = environment(out)["LEAN_PATH"]
    local = [".p05-c3-rup", ".p14-fiber-complement", ".direct-upper-leaves", ".one-release", *BASE]
    dirs = [*args.dependency, *(HERE/d for d in local)]
    lean = shutil.which(args.lean)
    if lean is None:
        parser.error("missing Lean executable")
    compile_modules(out, modules, Path(lean).resolve(), dirs, 2300000, 2300000, False)
    if args.benchmark_four:
        four = args.benchmark_four.resolve()
        sample = (four/"P05C3FourG1728.lean").read_bytes()
        if sha256(sample).hexdigest() != "15a7c66f46ad5c15580289c1f62c3ce142ba7ad5b0dec5383438b631021f6c5e":
            raise ValueError("unexpected four-marking benchmark page")
        old = sample.decode()
        fast = old.replace("import P05C3FourSetup", "import P05C3FourSetup\nimport P05FastPaths")
        fast = fast.replace("(fun i => good i=true)", "(fun i => P05FastPaths.quick word raw keys 4 hint i=true)")
        end = "end Census.P05C3Rup.Word.P05C3Four"
        restored = ("theorem restored : Span (fun i => good i=true) 1728 192 := by\n"
                    "  simpa only [good,P05FastPaths.quick_eq] using G1728n192\n#print axioms restored\n")
        write(out, "FastPage", fast.replace(end, restored+end))
        write(out, "BaselinePage", old)
        compile_modules(out, ["FastPage", "BaselinePage"], Path(lean).resolve(),
                        [four, *dirs], 2300000, 2300000, False)


if __name__ == "__main__":
    main()
