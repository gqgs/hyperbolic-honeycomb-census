"""Check the p1_4 involution on all 414 charts and transport double choices."""
import argparse
from pathlib import Path

from archive_positive import compile_modules, write
from endpoint_transport import packed, inverse
from p05_wide_symmetry import permutations, pack_indices


HERE = Path(__file__).resolve().parent


def generate(out):
    modules = []

    def module(name, imports, lines):
        src = "\n".join([*("import " + x for x in imports), "",
            "namespace Census.P14DirectTransport", "open EndpointTransport",
            "set_option maxRecDepth 100000", "set_option maxHeartbeats 0",
            "set_option Elab.async false", *lines, "end Census.P14DirectTransport", ""])
        write(out / (name + ".lean"), src)
        modules.append(name)
        return name

    (_, states, charts), = permutations(1, 4, [1])
    if len(states) != 336 or len(charts) != 414:
        raise ValueError("unexpected original selector dimensions")
    code = [hex(packed(states)), hex(packed(inverse(states))),
            pack_indices(charts, 9), pack_indices(inverse(charts), 9)]
    base = module("P14DirectTransportData", ["EndpointTransportWide", "Tables"], [
        "def code : Code := ⟨" + ",".join(code) + "⟩",
        "theorem states : pointsOK p1_4 p1_4 code = true := by decide +kernel",
        "theorem inverseStates : pointsOK p1_4 p1_4 code.swap = true := by decide +kernel"])
    spans = []
    for start in range(0, len(charts), 8):
        size = min(8, len(charts) - start)
        name = "range" + str(start)
        module("P14DirectTransportBlock" + str(start), [base],
               [f"theorem {name} : chartRangeAt 9 p1_4 p1_4 code {start} {size} = true := by decide +kernel"])
        spans.append((start, size, name))
    imports = modules[1:]
    lines = []
    while len(spans) > 1:
        joined = []
        for j in range(0, len(spans), 2):
            start, size, left = spans[j]
            if j + 1 == len(spans):
                joined.append(spans[j])
                continue
            following, other, right = spans[j+1]
            if following != start + size:
                raise ValueError("discontinuous chart range")
            name = f"joined{start}_{size+other}"
            lines.append(f"private def {name} := range_join_at 9 p1_4 p1_4 code {start} {size} {other} {left} {right}")
            joined.append((start, size + other, name))
        spans = joined
    lines += [f"theorem compatible : WideCompatible p1_4 p1_4 code 9 := compatible_at 9 _ _ _ states inverseStates {spans[0][2]}",
              "#print axioms compatible"]
    module("P14DirectTransport", imports, lines)
    wrong = list(charts)
    wrong[409], wrong[410] = wrong[410], wrong[409]
    module("P14DirectTransportControl", [base], [
        "private def mismatched : Code := { code with options := " + pack_indices(wrong, 9) +
          ", inverseOptions := " + pack_indices(inverse(wrong), 9) + " }",
        "theorem inverseStillWorks : optionSlot 9 mismatched.inverseOptions (mismatched.optionAt 9 409) = 409 := by decide +kernel",
        "theorem rejectsWrongFlagMap : chartsAt 9 p1_4 p1_4 mismatched 409 = false := by decide +kernel",
        "#print axioms rejectsWrongFlagMap"])
    return modules


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--work", type=Path, required=True)
    p.add_argument("--dependency", type=Path, action="append", default=[])
    p.add_argument("--run", action="store_true")
    p.add_argument("--resume", action="store_true")
    p.add_argument("--rss-kib", type=int, default=1015808)
    a = p.parse_args()
    out = a.work.resolve()
    out.mkdir(exist_ok=True, parents=True)
    modules = generate(out)
    if a.run:
        deps = [d.resolve() for d in a.dependency]
        compile_modules(out, HERE, ["EndpointTransportWide",
                        "EndpointTransportSeeds", *modules, "P14DirectReduced"], deps,
                        a.rss_kib, a.resume)
    print(f"{len(modules)} generated modules for the involution", flush=True)


if __name__ == "__main__":
    main()
