"""Emit and optionally build an independently checkable conditional contradiction.

Prerequisite: canonical compact DIMACS and matching per-clause facts. The
bundled CaDiCaL executable from Lean 4.24 supplies only untrusted RUP hints.
"""
from pathlib import Path
import argparse
import os
import re
import subprocess
import time
from bit_rup_cube import condition
from bit_rup_chunks import chunks, write_shards
from bit_rup_slice import backward, header, sha


def generate(compact,facts,output,units,name,solver,semantic_size=0):
    if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", name) or semantic_size < 0:
        raise ValueError("invalid namespace or negative semantic interval size")
    output.mkdir(parents=True,exist_ok=True)
    cnf=output/(name+".cnf"); trace=output/(name+".lrat")
    source_ids=condition(compact,cnf,units,facts)
    p=subprocess.run([str(solver),"--no-binary","--lrat","-q",str(cnf),str(trace)],
                     stdout=subprocess.PIPE)
    if p.returncode!=20: raise ValueError(f"CaDiCaL returned {p.returncode}")
    last=trace.read_bytes().splitlines()[-1].split()
    if last[1]!=b"0": raise ValueError("last proof step does not conclude the empty clause")
    target=int(last[0]); used,_,stats=backward(trace,target,header(cnf)[1],True)
    index=source_ids + [-i for i in range(1,len(units)+1)]
    manifest=output/(name+".inputs")
    manifest.write_text("".join(f"{index[j-1]}\n" for j in sorted(used)))
    cert=chunks(cnf,trace,target,name,8,original_vars=True)
    total=len(used)+stats[0]
    mods=write_refutation(cert,output,name,len(used),semantic_size)
    print(f"input_rows={len(used)} learned={stats[0]} hints={stats[1]} longest={stats[2]} target={target} final_local={total-1}")
    print(f"cnf_sha256={sha(cnf)} trace_sha256={sha(trace)} semantic_input_indices={manifest}")
    return mods


def write_refutation(cert,output,name,initial_count,semantic_size=0):
    """Expose a contradiction when the last certified literal row is empty."""
    end=f"end Census.BitRup.{name}"
    final=f"""theorem contradiction (a : Nat → Bool)
    (initial : ∀ i < {initial_count}, Sparse.Satisfies a (row i)) : False := by
  obtain ⟨k,h,_⟩ := consequence a initial
  change k ∈ ([] : List Nat) at h
  exact List.not_mem_nil h

#print axioms contradiction
"""
    cert=cert.replace(end,final+end)
    mods=write_shards(cert,output,name,18)
    if semantic_size:
        mods=semantic_shards(cert,output,name,mods,semantic_size)
    return mods


def semantic_shards(cert,directory,name,modules,size):
    """Split large semantic induction into independent intervals of row IDs."""
    source=(directory/(name+".lean")).read_text()
    transcript=source[:source.index("theorem consequence ")]
    # Split at fresh declarations; the prefixes contain only imports/settings.
    starts=list(re.finditer(r"^private theorem derive(\d+) ",transcript,re.M))
    if not starts: raise ValueError("expected learned clauses")
    idx=[int(m[1]) for m in starts]
    if idx != list(range(idx[0],idx[-1]+1)): raise ValueError("noncontiguous local IDs")
    proof={i:transcript[m.start():(starts[k+1].start() if k+1<len(starts) else len(transcript))]
           for k,(i,m) in enumerate(zip(idx,starts))}
    numeric={}
    for mod in modules[1:-1]:
        for decl in re.findall(r"^theorem (\w+) :", (directory/(mod+".lean")).read_text(),re.M):
            numeric[decl]=mod
    semantic=[]
    ends=[]
    for k in range(0,len(idx),size):
        span=idx[k:k+size];lo,hi=span[0],span[-1]+1
        mod=f"{name}S{k//size:04}"; semantic.append(mod);ends.append(hi)
        use=sorted({numeric[decl] for i in span for decl in
                    re.findall(r"\b(?:start|units|final)[0-9_]+\b",proof[i])})
        file=[*(f"import {m}" for m in use), f"namespace Census.BitRup.{name}",
              "set_option maxHeartbeats 0","set_option maxRecDepth 120000",
              *(proof[i] for i in span),
              f"theorem extend{hi} (a : Nat → Bool) (before : ∀ j < {lo}, Sparse.Satisfies a (row j)) :",
              f"    ∀ j < {hi}, Sparse.Satisfies a (row j) := by"]
        prior="before"
        for i in span:
            file.extend([f"  have p{i+1} : ∀ j < {i+1}, Sparse.Satisfies a (row j) := by",
                         "    intro j hj; rcases Nat.lt_succ_iff_lt_or_eq.mp hj with low | rfl",
                         f"    · exact {prior} j low",f"    · exact derive{i} a {prior}"])
            prior=f"p{i+1}"
        file.extend([f"  exact {prior}",f"end Census.BitRup.{name}",""])
        (directory/(mod+".lean")).write_text("\n".join(file))
    end=idx[-1]+1
    top=[*(f"import {m}" for m in semantic),f"namespace Census.BitRup.{name}",
         "set_option maxRecDepth 120000",f"theorem consequence (a : Nat → Bool) (initial : ∀ i < {idx[0]}, Sparse.Satisfies a (row i)) :",
         f"    Sparse.Satisfies a (row {end-1}) := by"]
    prior="initial"
    for finish in ends:
        top.append(f"  have q{finish} := extend{finish} a {prior}")
        prior=f"q{finish}"
    top.append(f"  exact {prior} {end-1} (by decide)")
    top.append(source[source.index("theorem contradiction "):])
    (directory/(name+".lean")).write_text("\n".join(top))
    return modules[:-1]+semantic+[name]

def build(lean,source,out,limit,extra_paths=()):
    out.mkdir(parents=True,exist_ok=True)
    child=subprocess.Popen([str(lean),"-j1","-M900","--root="+str(source.parent),"-o",
                            str(out/(source.stem+".olean")),str(source)],
                           env=dict(os.environ,LEAN_PATH=os.pathsep.join(str(p.resolve()) for p in (out,*extra_paths))))
    start=time.monotonic(); peak=0
    while child.poll() is None:
        status=Path(f"/proc/{child.pid}/status")
        try:
            rss=next((int(s.split()[1]) for s in status.read_text().splitlines() if s.startswith("VmRSS:")),0)
            peak=max(peak,rss)
            if rss>limit*1024:
                child.kill()
                break
        except FileNotFoundError:
            pass
        time.sleep(.03)
    if child.wait()!=0: raise RuntimeError(f"Lean failed on {source.name}; observed {peak} KiB")
    print(f"{source.stem}: {time.monotonic()-start:.3f} seconds, peak {peak} KiB",flush=True)
    return peak


if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("output",type=Path)
    p.add_argument("units",type=int,nargs="+")
    p.add_argument("--compact",type=Path,default=Path(".trivial-search/p2_5.compact.cnf"))
    p.add_argument("--facts",type=Path,default=Path(".trivial-search/p2_5.compact.facts"))
    p.add_argument("--toolchain",type=Path,default=Path("../lean-4.24.0-linux/bin"))
    p.add_argument("--name",default="BitRupP25Branch")
    p.add_argument("--olean-dir",type=Path,help="build with a single pinned Lean process per shard")
    p.add_argument("--rss-mib",type=int,default=1120)
    p.add_argument("--semantic-size",type=int,default=0,help="derived rows per independent semantic induction interval")
    a=p.parse_args()
    modules=generate(a.compact,a.facts,a.output,a.units,a.name,a.toolchain/"cadical",a.semantic_size)
    if a.olean_dir:
        start=time.monotonic(); peak=0
        for m in modules:
            peak=max(peak,build(a.toolchain/"lean",a.output/(m+".lean"),a.olean_dir,a.rss_mib))
        print(f"all {len(modules)} modules checked in {time.monotonic()-start:.2f} seconds, peak {peak} KiB")
