"""Build every listed theorem from source, then execute the whole-register endpoint check."""

import argparse
import hashlib
import json
import os
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from generate import HERE
from generate import main as generate
from link_data import emit as links
from register import emit as register
from face_cases import emit as faces
from fan_cases import emit as fans
from solid_cases import emit as solids
from negative_cases import emit as negative

CORE = [
    "Links",
    "LinkData",
    "Finite",
    "Tables",
    "FullLink",
    "Opposite1",
    "Opposite2",
    "Opposite3",
    "Rup",
    "Fixture",
    "ArchiveCore",
    "ArchiveFacts",
    "RuntimeData",
]
GEOMETRY = [
    "Geometry",
    "SolidMetric",
    "RootOrbits",
    "Observations",
    "Covering",
    "UniformBalls",
    "UniformCovering",
    "CompactDevelopment",
    "Cocompact",
    "AmbientCompact",
    "SiteFan",
    "FanAdapter",
    "SiteChart",
    "Projective",
    "ProjectiveHull",
    "SiteSolids",
    "ActualStar",
    "SiteEdgeMetric",
    "BranchDevelopment",
    "CompactBranches",
    "NegativeSearch",
    "FaceReality",
    "KleinDevelopment",
    "WaterLattice",
    "WaterWindow",
    "WaterRegions",
    "PieceGluing",
    "WaterMosaic",
]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--mathlib",
        type=Path,
        default=HERE,
        help="use an existing Lake checkout with the pinned mathlib dependencies",
    )
    parser.add_argument(
        "--jobs", type=int, default=1, choices=(1, 2), help="concurrent register groups"
    )
    parser.add_argument(
        "--build-dir",
        type=Path,
        default=HERE / ".checked",
        help="directory for fresh project object files",
    )
    parser.add_argument("--endpoint-only", action="store_true",
                        help="rebuild the endpoint proofs and all their project dependencies")
    parser.add_argument("--prepare-endpoint", action="store_true",
                        help="regenerate and hash-check the endpoint sources without compiling Lean")
    parser.add_argument("--positive-kernel", type=Path,
                        help="with --endpoint-only, also check the marked lower bound using the "
                             "kernel directory built by trivial_positive_release.py")
    args = parser.parse_args()
    if args.positive_kernel and not args.endpoint_only:
        parser.error("--positive-kernel requires --endpoint-only")
    build = args.build_dir.resolve()
    build.mkdir(exist_ok=True, parents=True)
    generate()
    register()
    links()
    fans()
    solids()
    negative()
    faces()
    for entry in (HERE / "generated.sha256").read_text().splitlines():
        expected, filename = entry.split(maxsplit=1)
        if hashlib.sha256((HERE / filename).read_bytes()).hexdigest() != expected:
            raise RuntimeError("Generated source changed: " + filename)
    if args.prepare_endpoint:
        from one_cap_checkpoint import prepare_endpoint
        prepare_endpoint(HERE)
        print("Verified both generated-source manifests.", flush=True)
        return
    work = args.mathlib.resolve()
    checkout = work if (work / "Mathlib").is_dir() else work / ".lake/packages/mathlib"
    revision = subprocess.check_output(
        ["git", "-C", str(checkout), "rev-parse", "HEAD"], text=True
    ).strip()
    if revision != "f897ebcf72cd16f89ab4577d0c826cd14afaafc7":
        raise RuntimeError("This package expects its pinned mathlib revision.")
    env_info = subprocess.check_output(
        [
            "lake",
            "env",
            sys.executable,
            "-c",
            "import os,shutil,json; print(json.dumps([shutil.which('lean'),os.environ['LEAN_PATH']]))",
        ],
        cwd=work,
        text=True,
    )
    lean, search = json.loads(env_info.strip().splitlines()[-1])
    assert "version 4.24.0" in subprocess.check_output([lean, "--version"], text=True)
    search = os.pathsep.join(
        str((work / p).resolve()) for p in search.split(os.pathsep) if p
    )
    env = dict(os.environ, LEAN_PATH=str(build) + os.pathsep + search)

    if args.positive_kernel:
        env["LEAN_PATH"] += os.pathsep + str(args.positive_kernel.resolve())
    compiled = set()

    def compile_module(name):
        path = Path(*name.split("."))
        target = (build / path).with_suffix(".olean")
        target.parent.mkdir(parents=True, exist_ok=True)
        command = [
            lean,
            "--root=" + str(HERE),
            "-j",
            "1",
            "-s",
            "49152",
            "-o",
            str(target),
            str((HERE / path).with_suffix(".lean")),
        ]
        result = subprocess.run(
            command,
            check=False,
            cwd=HERE,
            env=env,
            text=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
        )
        print(name, result.stdout.strip(), flush=True)
        if (
            result.returncode
            or "declaration uses 'sorry'" in result.stdout
            or "sorryAx" in result.stdout
            or "Lean.ofReduceBool" in result.stdout
            or "Lean.trustCompiler" in result.stdout
        ):
            raise RuntimeError(f"uncertified build: {name} (Lean exit {result.returncode})")

        compiled.add(name)

    from one_cap_checkpoint import build_endpoint
    if args.endpoint_only:
        build_endpoint(HERE, compile_module)
        if args.positive_kernel:
            compile_module("MarkedPositiveTotal")
        print(f"Verified {len(compiled)} endpoint modules from source.", flush=True)
        return

    for name in CORE + GEOMETRY:
        compile_module(name)
    groups = ["Register." + p.stem for p in sorted((HERE / "Register").glob("G*.lean"))]
    with ThreadPoolExecutor(args.jobs) as pool:
        list(pool.map(compile_module, groups))
    with ThreadPoolExecutor(args.jobs) as pool:
        for directory, pattern in [
            ("FanCases", "Case*"),
            ("SolidCases", "Case*"),
            ("FaceCases", "Data*"),
            ("FaceCases", "M*"),
            ("FaceCases", "Case*"),
            ("NegativeCases", "G*"),
            ("NegativeCases", "Case*"),
        ]:
            names = [
                directory + "." + f.stem
                for f in sorted((HERE / directory).glob(pattern + ".lean"))
            ]
            list(pool.map(compile_module, names))
    compile_module("WaterNearest")
    for name in [
        "WaterCells",
        "WaterSubdivision",
        "WaterIsometries",
        "WaterCover",
        "WaterFaces",
        "WaterGluing",
        "WaterRegister",
        "SolidDiameters",
        "WaterInventory",
        "WaterTiling",
        "WaterAxes",
        "WaterFlagOrbits",
        "WaterObstruction",
    ]:
        compile_module(name)
    compile_module("RegisterTotals")
    compile_module("Correspondence")
    from chamber_checkpoint import build_extensions
    build_extensions(HERE, compile_module)
    build_endpoint(HERE, compile_module, compiled)
    subprocess.run(
        [lean, "--root=" + str(HERE), "--run", str(HERE / "RuntimeCheck.lean")],
        cwd=HERE,
        env=env,
        check=True,
    )


if __name__ == "__main__":
    main()
