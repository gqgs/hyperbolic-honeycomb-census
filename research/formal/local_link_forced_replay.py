"""Replay the forced physical converses using the pinned Lean and prerequisite objects.

Example: python -B local_link_forced_replay.py --prebuilt .local-link/olean
    --prebuilt .physical-align --prebuilt .fan-local --prebuilt .one-release
    --prebuilt .one-work --chambers
"""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
BASE = ["ForcedPhysical", "ForcedPhysicalData", "ForcedPhysicalCases",
        "ForcedPhysicalOriginal", "ForcedPhysicalStates", "ForcedPhysicalEquivalence"]


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--prebuilt", action="append", type=Path, default=[])
    p.add_argument("--build", type=Path, default=HERE / ".forced-physical")
    p.add_argument("--lean", type=Path, default=HERE.parent / "lean-4.24.0-linux/bin/lean")
    p.add_argument("--chambers", action="store_true")
    p.add_argument("--chamber-only", action="store_true", help="reuse an already checked forced-link core")
    p.add_argument("--resume", action="store_true", help="reuse receipts for this Lean version, source and imported object hashes")
    p.add_argument("--rss-kib", type=int, default=3500000)
    p.add_argument("--available-kib", type=int, default=700000)
    a = p.parse_args()
    out = a.build.resolve()
    out.mkdir(exist_ok=True, parents=True)
    binary = a.lean.resolve()
    if "version 4.24.0," not in subprocess.check_output([binary, "--version"], text=True):
        p.error("Lean 4.24.0 required")
    subprocess.run([sys.executable, "-B", HERE / "local_link_forced.py", "--check"], check=True)
    caches = [d.resolve() for d in a.prebuilt]
    paths = [out, *caches, *(HERE / ".lake/packages").glob("*/.lake/build/lib/lean")]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)))
    targets = BASE + (["ForcedPhysicalChambers"] if a.chambers else [])
    if a.chamber_only:
        targets = ["ForcedPhysicalChambers"]
    # Lean resolves the first matching top-level namespace directory as a unit.
    # A partially built chamber namespace also needs its earlier cached siblings.
    for prefix in ("FanCases", "SolidCases", "FaceCases"):
        prior = [(d / prefix) for d in caches]
        if any(d.is_dir() for d in prior):
            for d in prior:
                for obj in d.glob("*.olean"):
                    dest = out / prefix / obj.name
                    if not dest.exists():
                        dest.parent.mkdir(exist_ok=True)
                        dest.symlink_to(obj.resolve())
    done = set()

    def visit(n):
        if n in done:
            return
        module = Path(*n.split("."))
        src = HERE / module.with_suffix(".lean")
        if not src.is_file() or (n not in targets and
                any((d / module.with_suffix(".olean")).is_file() for d in caches)):
            return
        deps = re.findall(r"^import (\S+)\s*$", src.read_text(), re.M)
        for dependency in deps:
            visit(dependency)
        done.add(n)
        (out / module.parent).mkdir(exist_ok=True, parents=True)
        digest = hashlib.sha256(subprocess.check_output([binary, "--version"]) + src.read_bytes())
        for dep in deps:
            mod = Path(*dep.split(".")).with_suffix(".olean")
            obj = next((d / mod for d in paths if (d / mod).is_file()), None)
            if obj is not None:
                with obj.open("rb") as imported:
                    digest.update(hashlib.file_digest(imported, "sha256").digest())
        receipt = out / module.with_suffix(".sha256")
        if a.resume and (out / module.with_suffix(".olean")).is_file() and receipt.is_file() and receipt.read_text() == digest.hexdigest():
            return
        print("checking", n, flush=True)
        start = time.monotonic()
        log = out / module.with_suffix(".log")
        with log.open("w") as handle:
            proc = subprocess.Popen([binary, "-j1", "-DElab.async=false", "-s49152", "-o",
                out / module.with_suffix(".olean"), src], cwd=HERE, env=env, stdout=handle,
                stderr=subprocess.STDOUT)
            peak = 0
            while proc.poll() is None:
                try:
                    status = Path(f"/proc/{proc.pid}/status").read_text()
                except FileNotFoundError:
                    continue
                match = re.search(r"^VmRSS:\s+(\d+)", status, re.M)
                if match:
                    peak = max(peak, int(match[1]))
                avail = int(re.search(r"^MemAvailable:\s+(\d+)", Path("/proc/meminfo").read_text(), re.M)[1])
                if peak > a.rss_kib or avail < a.available_kib:
                    proc.kill()
                    proc.wait()
                    raise MemoryError(f"{n}: peak RSS {peak} KiB, available {avail} KiB")
                time.sleep(.2)
        msg = log.read_text()
        if proc.returncode or re.search(r"sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler", msg):
            raise RuntimeError(f"{n}: {msg}")
        receipt.write_text(digest.hexdigest())
        print(f"{n}: {time.monotonic()-start:.2f}s {peak} KiB", msg.strip(), flush=True)
    for target in targets:
        visit(target)


if __name__ == "__main__":
    main()
