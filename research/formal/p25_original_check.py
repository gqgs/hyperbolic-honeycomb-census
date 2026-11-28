"""Check the original p2_5 or p1_4 geometric source clauses in bounded Lean modules.

Run generate.py, prepare the geometric upper packet and build the endpoint
dependencies. Supply the path to those checked objects with --deps.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import os
import sys
from pathlib import Path
import subprocess
import time
from p25_original import HERE, INPUT_TABLES, THREE, balanced, output_bank, read_original

SHARD = 128
def header(table):
    return [f"namespace {table.namespace}", f"open BitRup BitRup.Lanes TrivialCompact TrivialMask TrivialChain.{table.name}",
            "set_option maxRecDepth 100000","set_option maxHeartbeats 0","set_option Elab.async false"]


def write(out, table, name, lines):
    src = out / (name + ".lean")
    content = "\n".join(lines + [f"end {table.namespace}", ""])
    if not src.is_file() or src.read_text() != content:
        src.write_text(content)


def joined(predicate, spans, prefix):
    terms = []
    while len(spans) > 1:
        after = []
        for j in range(0, len(spans), 2):
            if j + 1 == len(spans):
                after.append(spans[j])
                continue
            a, n, x = spans[j]
            b, m, y = spans[j+1]
            assert a+n == b
            name = f"{prefix}_{a}_{n+m}"
            terms.append(f"theorem {name} : segment {predicate} {a} {n+m} = true := "
                         f"segment_join {predicate} {a} {n} {m} {x} {y}")
            after.append((a,n+m,name))
        spans = after
    return terms, spans[0][2]


def generate(out, clauses, limit, table=THREE):
    output_bank(out, clauses, table)
    prefix, name = table.prefix, table.name
    preamble = header(table)
    hints = [{"row":4*k, "clash":1, "path":4*k+2}[tag] for _,tag,k in clauses]
    blocks = [hex(sum(v << (12*j) for j,v in enumerate(hints[start:start+128])))
              for start in range(0,len(hints),128)]
    hdata = [f"import {prefix}UpperOriginalData", "import trivial_search_compact", f"import trivial_search_{name}",
             "import TrivialMaskTables", *preamble,"private def hintPage (j : Nat) : Nat :=",
             "  "+balanced(list(range(len(blocks))), blocks), "",
             "def originalHint (i : Nat) : Hint :=",
             "  let k := (hintPage (i / 128) >>> (12 * (i % 128))) % 4096",
             "  match k%4 with | 0 => .row (k/4) | 1 => .clash | _ => .polygon (k/4)", "",
             "def originalCheck (i : Nat) := check problem index (fun _ => 0) 0 (original i) (originalHint i)"]
    write(out, table, prefix+"OriginalCheck", hdata)
    names, allspans = [], []
    for start in range(0,limit,SHARD):
        finish = min(start+SHARD,limit)
        spans = [(i,min(8,finish-i),f"orig_{i}") for i in range(start,finish,8)]
        lines=[f"import {prefix}OriginalCheck",*preamble]
        for i,n,label in spans:
            lines.append(f"private theorem {label} : segment originalCheck {i} {n} = true := by decide +kernel")
        terms,label=joined("originalCheck",spans,"origJoined")
        lines.extend(terms)
        key=f"originalSpan_{start}_{finish-start}"
        lines.append(f"theorem {key} : segment originalCheck {start} {finish-start} = true := {label}")
        name=f"{prefix}OriginalS{start//SHARD:04}"
        write(out,table,name,lines)
        names.append(name)
        allspans.append((start,finish-start,key))
    terms,label = joined("originalCheck",allspans,"originalRange")
    name = prefix+"UpperOriginal" if limit == table.clauses else f"{prefix}UpperOriginal{limit}"
    theorem = "original_valid" if limit == table.clauses else f"original_valid_{limit}"
    write(out, table, name, ["import "+m for m in names] + preamble + terms + [
        f"theorem {theorem} (ids : List Nat) (sol : ids ∈ fullSolutions Census.{table.name}) (i : Nat) (hi : i < {limit}) :",
        "    Sparse.Satisfies (TrivialMask.mask ids).testBit (original i) :=",
        f"  clause_sound problem cleanOptions good_{table.name} index indexed (fun _ => 0) 0 ids sol (fun _ h => by omega)",
        f"    (original i) (originalHint i) (segment_at originalCheck {limit} i {label} hi)",
        f"#print axioms {theorem}"])
    return names, name


def compile_one(out, mod, lean, dirs, cached, src=None):
    src = src or (out / (mod+".lean"))
    target = out / (mod+".olean")
    stamp = out / (mod+".verified")
    fingerprint=sha256(src.read_bytes())
    for line in src.read_text().splitlines():
        if line.startswith("import "):
            for dep in line.split()[1:]:
                relative=Path(*dep.split(".")).with_suffix(".olean")
                path=next((d/relative for d in dirs if (d/relative).is_file()),None)
                if path is None:
                    if dep.split(".")[0] in {"Init", "Std", "Lean"}:
                        continue
                    raise FileNotFoundError(dep+".olean")
                fingerprint.update(sha256(path.read_bytes()).digest())
    key = fingerprint.hexdigest()
    if cached and target.exists() and stamp.exists() and stamp.read_text() == key:
        return
    st=time.monotonic()
    r=subprocess.run([lean,"-j1","-s","49152","-M","1500" ,"--root="+str(src.parent),"-o",str(target),str(src)],
                     env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,dirs))),
                     capture_output=True,text=True)
    report=r.stdout+r.stderr
    if r.returncode or any(x in report for x in ["declaration uses 'sorry'", "sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"]):
        raise RuntimeError(f"{mod} exited {r.returncode}: {report}")
    stamp.write_text(key)
    print(mod, f"{time.monotonic()-st:.2f}s", report.strip(),flush=True)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("packet",type=Path)
    p.add_argument("out",type=Path)
    p.add_argument("--deps",type=Path,nargs="+",default=[])
    p.add_argument("--lean", default=os.environ.get("LEAN","lean"))
    p.add_argument("--jobs",type=int,choices=[1,2,3,4],default=1)
    p.add_argument("--table",choices=INPUT_TABLES,default=THREE.name)
    p.add_argument("--limit",type=int)
    p.add_argument("--shards",nargs="+",type=int,help="build just the listed numeric shards")
    p.add_argument("--build",action="store_true")
    a=p.parse_args()
    table=INPUT_TABLES[a.table]
    if a.limit is None:
        a.limit=table.clauses
    if not 1 <= a.limit <= table.clauses:
        p.error("invalid prefix length")
    out=a.out.resolve()
    names,root=generate(out,read_original(a.packet,table),a.limit,table)
    if not a.build:
        return
    if "version 4.24.0," not in subprocess.check_output([a.lean,"--version"],text=True):
        raise RuntimeError("This proof is pinned to Lean 4.24.0")
    dirs=[out,*(d.resolve() for d in a.deps)]
    # Build any missing project prerequisites directly from the pinned sources.
    # An explicitly supplied dependency directory may be shared with other stages.
    def prerequisite(mod):
        if any((d/(mod+".olean")).is_file() for d in dirs[1:]):
            return
        if mod in prepared or mod.split(".")[0] in {"Init", "Std", "Lean"}:
            return
        source=HERE/(mod+".lean")
        if not source.is_file():
            if mod == "Tables":
                subprocess.run([sys.executable, "-B", "generate.py"], cwd=HERE, check=True)
            elif mod == "trivial_search_"+table.name:
                from trivial_search_indices import generate as index_data
                source=out/(mod+".lean")
                source.write_text(index_data(table.name))
            else:
                raise FileNotFoundError(source)
        for line in source.read_text().splitlines():
            if line.startswith("import "):
                for dep in line.split()[1:]:
                    prerequisite(dep)
        compile_one(out,mod,a.lean,dirs,True,source)
        prepared.add(mod)
    prepared=set()
    for dep in ["BitRupLanes","trivial_search_compact","trivial_search_"+table.name,"TrivialMaskTables"]:
        prerequisite(dep)
    build=lambda m:compile_one(out,m,a.lean,dirs,True)
    build(table.prefix+"UpperOriginalData")
    build(table.prefix+"OriginalCheck")
    wanted=names if a.shards is None else [names[i] for i in a.shards]
    with ThreadPoolExecutor(a.jobs) as pool:
        list(pool.map(build,wanted))
    if a.shards is None:
        build(root)


if __name__ == "__main__":
    main()
