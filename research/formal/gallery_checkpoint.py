"""Recheck the private physical gallery and selector comparison from source."""
import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess

HERE = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build-dir", type=Path, required=True)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--generated", type=Path, action="append", default=[],
                        help="Additional generated Lean source directory to recheck from source")
    parser.add_argument("modules", nargs="*", default=["GeometricSelectorComparison"])
    args = parser.parse_args()
    found = shutil.which(args.lean)
    lean = str(Path(found).resolve()) if found else None
    if lean is None or "version 4.24.0," not in subprocess.check_output([lean, "--version"], text=True):
        raise SystemExit("Use the project's pinned Lean 4.24.0 environment.")
    build = args.build_dir.resolve()
    build.mkdir(parents=True, exist_ok=True)
    packages = sorted(HERE.glob(".lake/packages/*/.lake/build/lib/lean"))
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [build, *packages])))
    done = {}
    roots = [HERE, *(p.resolve() for p in args.generated)]

    def locate(path):
        return next((root for root in roots if (root / path).is_file()), None)

    def visit(module):
        if module in done:
            return done[module]
        path = Path(*module.split(".")).with_suffix(".lean")
        source = locate(path)
        if source is None:
            raise FileNotFoundError(path)
        data = (source / path).read_bytes()
        digest = hashlib.sha256(data)
        for line in data.decode().splitlines():
            if line.startswith("import "):
                for name in line.split()[1:]:
                    dep = Path(*name.split(".")).with_suffix(".lean")
                    if locate(dep) is not None:
                        digest.update(visit(name).encode())
                    elif name.split(".")[0] not in {"Init", "Std", "Lean", "Batteries", "Mathlib"}:
                        raise FileNotFoundError(dep)
        signature = digest.hexdigest()
        out = (build / path).with_suffix(".olean")
        out.parent.mkdir(parents=True, exist_ok=True)
        stamp = out.with_suffix(".verified")
        if not (out.is_file() and stamp.is_file() and stamp.read_text() == signature):
            print("Checking", module, flush=True)
            cmd = [lean, "-j1", "-s49152", "--root=.", "-o", str(out), str(path)]
            run = subprocess.run(cmd, env=env, cwd=source, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            print(run.stdout, end="", flush=True)
            forbidden = ["sorryAx", "declaration uses 'sorry'", "Lean.ofReduceBool", "Lean.trustCompiler"]
            if run.returncode or any(term in run.stdout for term in forbidden):
                raise RuntimeError(module)
            stamp.write_text(signature)
        done[module] = signature
        return signature

    for module in args.modules:
        print(module, visit(module), flush=True)


if __name__ == "__main__":
    main()
