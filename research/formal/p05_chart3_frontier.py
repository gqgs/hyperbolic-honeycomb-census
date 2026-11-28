"""Generate the checked 127-obligation chart-3 frontier from positive witness hints."""
import argparse
from pathlib import Path
from three_cap_positive import table_data


def literal(xs):
    return "["+",".join(map(str,xs))+"]"


def emit(folder, bank):
    rows=table_data("p0_5")[-2]
    first,second=rows[12],rows[15]
    masks=[int(line) for line in bank.read_bytes().splitlines() if int(line)&8]
    for fix in [95,97]:
        base=[fix,49,3]
        leaves=[([j,i,*base] if j is not None else [i,*base]) for i in first for j in (second if i==323 else [None])]
        points=[]
        for s in leaves:
            b=sum(1<<i for i in set(s))
            points.append(sum((m&b)==b for m in masks))
        if len(points)!=63 or sum(points)!={95:2032,97:864}[fix] or max(points)!={95:220,97:134}[fix]:
            raise ValueError("Unexpected original positive witness columns")
        print(fix,"entries",len(points),"positive",sum(bool(x) for x in points),"max",max(points),"total",sum(points))
        lines=["import P05Chart3Frontier","namespace Census.P05Chart3.Frontier",
               "set_option Elab.async false","set_option maxRecDepth 12000","set_option maxHeartbeats 0",
               f"def caps{fix} : List Nat := {literal(points)}"]
        tail="(rfl : ([] : List Nat)=[])"
        for i,(s,value) in enumerate(zip(leaves,points)):
            lines.append(f"private theorem s{i} : lowerCount {literal(s)}={value} := by decide +kernel")
        lines.extend(["private theorem combine {a b : Nat} {xs ys : List Nat} (h:a=b) (t:xs=ys) : a::xs=b::ys := by rw [h,t]"])
        # Explicit lists avoid reducing any original selector while joining the checked integer results.
        def z(seq):
            return "["+",".join(f"lowerCount {literal(t)}" for t in seq)+"]"
        for i in range(56,-1,-8):
            tailTh=tail
            for j in reversed(range(i,min(i+8,63))):
                tailTh=f"(combine s{j} {tailTh})"
            lines += [f"private theorem rest{i} : {z(leaves[i:])}={literal(points[i:])} := {tailTh}"]
            tail=f"rest{i}"
        lines += [f"theorem values{fix} : (leaves {literal(base)}).map lowerCount=caps{fix} := rest0",
                  f"theorem total{fix} : ((leaves {literal(base)}).map lowerCount).sum={sum(points)} := by rw [values{fix}]; decide +kernel",
                  f"theorem max{fix} : ∀ t∈leaves {literal(base)}, lowerCount t ≤ {max(points)} := by",
                  f"  intro t h; have v : lowerCount t ∈ caps{fix} := by rw [←values{fix}]; exact List.mem_map_of_mem h",
                  f"  have ok : (caps{fix}.all (fun k => decide (k ≤ {max(points)})))=true := by decide +kernel",
                  "  exact of_decide_eq_true (List.all_eq_true.mp ok _ v)",
                  f"#print axioms values{fix}","end Census.P05Chart3.Frontier",""]
        (folder/f"P05Chart3Quota{fix}.lean").write_text("\n".join(lines))
    print("plus the doubled N(50,3) branch of size at least 100")


def build(folder, dependencies, lean):
    import os
    import shutil
    import subprocess
    import time
    from p05_chart3_replay import HERE, DEFAULT
    binary=shutil.which(lean)
    if not binary or "version 4.24.0," not in subprocess.check_output([binary,"--version"],text=True):
        raise ValueError("Use pinned Lean 4.24.0.")
    deps=[folder,*dependencies,HERE/".p05-chart3",*(HERE/p for p in DEFAULT),*sorted(HERE.glob(".lake/packages/*/.lake/build/lib/lean"))]
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(str(p.resolve()) for p in deps))
    for module in ["P05Chart3Frontier","P05Chart3Quota95","P05Chart3Quota97","P05Chart3Quota","P05Chart3Live"]:
        cwd=folder if module in ("P05Chart3Quota95","P05Chart3Quota97") else HERE
        proc=subprocess.Popen([binary,"-j1","-M480","-s4096","--root=.","-o",str(folder/(module+".olean")),module+".lean"],cwd=cwd,env=env)
        peak=0
        while proc.poll() is None:
            try:
                value=next(int(line.split()[1]) for line in Path(f"/proc/{proc.pid}/status").read_text().splitlines() if line.startswith("RssAnon:"))
                peak=max(peak,value)
            except (FileNotFoundError,StopIteration):
                pass
            if peak>700*1024:
                proc.kill();proc.wait();raise RuntimeError(module+" exceeded 700 MiB anonymous memory")
            time.sleep(0.1)
        if proc.returncode:
            raise subprocess.CalledProcessError(proc.returncode,module)
        print(f"Checked {module} with peak {peak} KiB anonymous",flush=True)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output",type=Path,required=True)
    parser.add_argument("--masks",type=Path,required=True)
    parser.add_argument('--build',action='store_true')
    parser.add_argument('--dependency',type=Path,action='append',default=[])
    parser.add_argument('--lean',default='lean')
    args=parser.parse_args()
    args.output.mkdir(exist_ok=True,parents=True)
    emit(args.output,args.masks)
    if args.build: build(args.output.resolve(),args.dependency,args.lean)
