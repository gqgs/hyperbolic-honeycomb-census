"""Compare propagation arithmetic on identical whole-upper rows and packed lookups.

First build the prefix with bit_rup_flat_upper.py. This benchmark changes
only the arithmetic group size and checker. The scalar and packed cases use
identical records, assignments and source signs.
"""
import argparse
import json
from pathlib import Path
import time
from bit_rup_branch import build

HERE = Path(__file__).resolve().parent


def benchmark(output, mode, band, per_file, samples, lean):
    meta = json.loads((output/"source-ids.json").read_text())
    ids = meta["ids"]
    first = sum(i < meta["original_base"] for i in ids)
    count = len(ids)-first
    out = output/"olean"
    if not (out/"UpperFlatData.olean").exists():
        raise ValueError("build the signed upper prefix before timing its numeric control")
    name = {"naive":"batch", "broadcast":"fastBatch", "scalar":"scalarBatch"}[mode]
    # UpperFlatData itself commits to the numerical width, base and hint
    # radix. Copy its checked definition, replacing just the algorithm.
    text = (output/"UpperFlatData.lean").read_text()
    formula, = [line for line in text.splitlines() if line.startswith("def band (")]
    control = formula.replace("def band (", "def operation (").replace("FlatLanes.batch",f"FlatLanes.{name}")
    ns = "namespace Census.BitRup.UpperFlatPilot"
    end = "end Census.BitRup.UpperFlatPilot"
    module = "Control"+mode.capitalize()+str(band)
    data = output/(module+".lean")
    data.write_text("\n".join(["import UpperFlatData","import BitRupFlatBroadcast",ns,control,end,""]))
    build(lean,data,out,1120)
    intervals = [(start, min(band,len(ids)-start)) for start in range(first,len(ids),band)]
    groups = [intervals[i:i+per_file] for i in range(0,len(intervals),per_file)]
    if samples and samples<len(groups):
        which = sorted(set(round(i*(len(groups)-1)/max(1,samples-1)) for i in range(samples)))
    else:
        which = list(range(len(groups)))
    peak = checked = 0
    start = time.monotonic()
    for j in which:
        f = output/(module+f"_{j}.lean")
        f.write_text("\n".join([f"import {module}",ns,"set_option maxHeartbeats 0",
            "set_option maxRecDepth 150000",
            *(f"theorem c{mode}{band}_{s} : operation {s} {n} = true := by decide +kernel" for s,n in groups[j]),end,""]))
        peak=max(peak,build(lean,f,out,1120))
        checked += sum(n for _,n in groups[j])
    print(f"{mode}, {band} rows per test, {checked}/{count} learned rows, "
          f"{time.monotonic()-start:.2f}s, peak {peak} KiB",flush=True)


if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("output",type=Path)
    p.add_argument("--modes",nargs="+",choices=("scalar","broadcast","naive"),default=("scalar","broadcast"))
    p.add_argument("--band",type=int,default=8)
    p.add_argument("--per-file",type=int,default=4)
    p.add_argument("--sample",type=int,default=0)
    p.add_argument("--lean",type=Path,default=HERE.parent/"lean-4.24.0-linux"/"bin"/"lean")
    a=p.parse_args()
    if a.band<1 or a.per_file<1 or a.sample<0:p.error("invalid batch or sample size")
    build(a.lean,HERE/"BitRupFlatBroadcast.lean",a.output/"olean",1120)
    for mode in a.modes:
        benchmark(a.output,mode,a.band,a.per_file,a.sample,a.lean)
