"""Generate or compare independent SAT model files, optionally with prior witnesses."""

import argparse
import hashlib
import json
import struct
import subprocess
import tempfile
from pathlib import Path

from audit_geometry import CAPSETS, Geometry, Problem, cross, dot, subgroups


def process(
    case, directory, executable, enumerate_models, reference=None, backend="cadical195"
):
    geo = Geometry(CAPSETS[case])
    groups = [frozenset(geo.group)] if case >= 4 else subgroups(geo.group)
    directory.mkdir(parents=True, exist_ok=True)
    records = [[] for _ in groups]
    if reference is not None:
        seen = set()
        for line in reference.read_text().splitlines():
            if not line.startswith("witness "):
                continue
            data = tuple(map(int, line.split()[1:]))
            k, group, *choices = data
            assert k == case and data not in seen
            seen.add(data)
            records[group].append(choices)
        if case < 3:
            assert seen, "empty original witness list"
    inputs = [str(len(groups))]
    with tempfile.TemporaryDirectory() as tmp:
        for i, h in enumerate(groups):
            p = Problem(geo, h)
            n = len(p.reps)
            src = directory / f"audit-models-{case}-{i}.bin"
            if enumerate_models:
                from audit_sat import run

                run(case, i, src, backend)
            if src.stat().st_size % (2 * n):
                raise ValueError("truncated SAT model file")
            dst = "-"
            if reference is not None:
                file = Path(tmp) / f"prior-{i}.bin"
                dst = str(file)
                with file.open("wb") as stream:
                    for choices in records[i]:
                        # The previous format numbers sorted endpoint relations
                        # from zero and repeats a chosen variable on both blocks.
                        edges = [p.options[v] for v in set(choices)]
                        end = dict(pair for pairs in edges for pair in pairs)
                        assert len(end) == n and sum(map(len, edges)) == n
                        stream.write(
                            struct.pack("<" + "H" * n, *(end[j] for j in range(n)))
                        )
            inputs.append(f"{n} {json.dumps(str(src))} {json.dumps(dst)}")

            def orientation(flag):
                a, b, c = (geo.pts[t] for t in geo.flags[flag])
                d = dot(a, cross(b, c))
                assert d
                return 1 if d > 0 else -1

            root_reverses = any(
                orientation(geo.action[k][0]) != orientation(0) for k in h
            )
            site_sign = [0 if root_reverses else orientation(x) for x in p.reps]
            inputs.extend(
                " ".join(map(str, t)) for t in zip(p.tag, p.s1, p.s2, p.s3, site_sign)
            )
        target = directory / f"audit-classes-{case}.bin"
        subprocess.run(
            [executable, str(target)],
            input="\n".join(inputs) + "\n",
            text=True,
            check=True,
        )
        with target.open("rb") as f:
            print(
                "canonical table SHA-256",
                case,
                hashlib.file_digest(f, "sha256").hexdigest(),
            )
    if case >= 4:
        # The direction and one incident solid flag fix the placed neighboring
        # star. Count distinct target frames, allowing the entire target K.
        for physical in geo.at.values():
            f = physical[0]
            images = {dict(c)[f] for c in geo.charts if c[0][0] in physical}
            assert len({min(a[t] for a in geo.action.values()) for t in images}) == 1
        print("All 30 continuation directions forced.")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("case", type=int, choices=range(6))
    ap.add_argument("directory", type=Path)
    ap.add_argument("minimizer", type=Path)
    ap.add_argument("--enumerate", action="store_true")
    ap.add_argument("--reference", type=Path)
    ap.add_argument("--solver", default="cadical195")
    args = ap.parse_args()
    process(
        args.case,
        args.directory.resolve(),
        str(args.minimizer.resolve()),
        args.enumerate,
        args.reference,
        args.solver,
    )
