"""Build a generated leaf-count-indexed forest in dependency order, one Lean process."""
import argparse
import os
from pathlib import Path
import subprocess
import time


def build(lean, output, prebuilt):
    formal = Path(__file__).resolve().parent
    output = output.resolve()
    lean = lean.resolve()
    env = dict(os.environ)
    prebuilt=[Path(d).resolve() for d in prebuilt]
    env["LEAN_PATH"] = os.pathsep.join([str(output),*(str(d) for d in prebuilt),""])
    if "version 4.24.0" not in subprocess.check_output([lean,"--version"],text=True):
        raise RuntimeError("this certificate pins Lean 4.24.0")
    names=[]
    seen=set()
    def include(name):
        if name in seen:
            return
        seen.add(name)
        src=output/(name+".lean")
        if not src.exists():
            src=formal/(name+".lean")
        if not src.exists():  # Lean's bundled Init/Std modules
            if name!="Init" and not (name=="Std" or name.startswith("Std.")):
                raise RuntimeError(f"missing Lean source {name}")
            return
        if any((d/(name+".olean")).exists() for d in prebuilt):
            return
        with src.open() as stream:
            for line in stream:
                if line.startswith("import "):
                    for dep in line[7:].split():
                        include(dep)
        names.append(name)
    for name in [*(output/"P25Forest.modules").read_text().splitlines(),
                 "trivial_search_forest_bridge","trivial_search_forest_align"]:
        include(name)
    start = time.monotonic()
    for name in names:
        src = (output if (output/(name+".lean")).exists() else formal)/(name+".lean")
        dest = output/(name+".olean")
        print("Checking",name,flush=True)
        with subprocess.Popen([lean,"-j","1","-M","700","-o",dest,src],
                              env=env,cwd=formal) as job:
            peak = 0
            while job.poll() is None:
                try:
                    rss = next(int(s.split()[1]) for s in Path(f"/proc/{job.pid}/status").read_text().splitlines()
                               if s.startswith("VmRSS:"))
                    peak=max(peak,rss)
                    if rss>1024*1024:
                        job.kill()
                        raise RuntimeError(f"one-GiB RSS limit reached by {name}")
                except (OSError,StopIteration):
                    pass
                time.sleep(.1)
            if job.returncode:
                raise SystemExit(job.returncode)
        print(name,f"{peak} KiB peak",flush=True)
    print(f"Completed in {time.monotonic()-start:.2f}s",flush=True)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("lean",type=Path)
    p.add_argument("output",type=Path)
    p.add_argument("--prebuilt",type=Path,action="append",default=[],help="optional prechecked dependency directory")
    a=p.parse_args()
    build(a.lean,a.output,a.prebuilt)
