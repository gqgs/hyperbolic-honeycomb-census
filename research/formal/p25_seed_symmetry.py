"""Emit the missing transposition and the checked chart-seed transports for p2_5."""
from pathlib import Path
import argparse

from endpoint_transport import inverse, packed
from p05_wide_symmetry import pack_indices, permutations

ROOT = Path(__file__).resolve().parent


def emit(out):
    out.mkdir(parents=True, exist_ok=True)
    plan = []

    def put(name, imports, body):
        (out / (name + ".lean")).write_text("\n".join(
            [*("import " + m for m in imports), "", "namespace Census.P25SeedSym",
             "open EndpointTransport", "set_option maxRecDepth 100000",
             "set_option maxHeartbeats 0", "set_option Elab.async false",
             *body, "end Census.P25SeedSym", ""]))
        plan.append(name)
        return name

    _, states, charts = next(permutations(2, 5, [1]))
    if len(states) != 336 or len(charts) != 366:
        raise ValueError("wrong table for the second transposition")
    data = put("P25SeedG1Data", ["EndpointTransportWide", "Tables"], [
        "def first : Code := ⟨" + ",".join([hex(packed(states)), hex(packed(inverse(states))),
            pack_indices(charts, 9), pack_indices(inverse(charts), 9)]) + "⟩",
        "theorem forward : pointsOK p2_5 p2_5 first=true := by decide +kernel",
        "theorem backward : pointsOK p2_5 p2_5 first.swap=true := by decide +kernel"])
    deps = []
    spans = []
    for start in [*range(0, 240, 16), *range(240, len(charts), 8)]:
        n = min(16 if start < 240 else 8, len(charts)-start)
        label = f"span{start}_{n}"
        deps.append(put(f"P25SeedG1B{start:03}", [data], [
            f"theorem {label} : chartRangeAt 9 p2_5 p2_5 first {start} {n}=true := by decide +kernel"]))
        spans.append((start, n, label))
    glue = []
    while len(spans) > 1:
        pairs = []
        for i in range(0, len(spans), 2):
            start, n, a = spans[i]
            if i+1 == len(spans):
                pairs.append(spans[i])
                continue
            other, delta, b = spans[i+1]
            assert other == start+n
            label = f"span{start}_{n+delta}"
            glue.append(f"private def {label} := range_join_at 9 p2_5 p2_5 first {start} {n} {delta} {a} {b}")
            pairs.append((start, n+delta, label))
        spans = pairs
    put("P25SeedG1", deps, glue + [
        f"theorem compatible : WideCompatible p2_5 p2_5 first 9 := compatible_at _ _ _ _ forward backward {spans[0][2]}",
        "#print axioms compatible"])
    for m in ["P25SeedTransport", "P25SeedWords", "P25SeedRoot"]:
        (out/(m+".lean")).write_bytes((ROOT/(m+".lean")).read_bytes())
        plan.append(m)
    (out/"P25Seed.modules").write_text("\n".join(plan)+"\n")


if __name__ == "__main__":
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument("out",type=Path)
    emit(a.parse_args().out)
