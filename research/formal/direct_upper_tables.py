"""Regenerate or independently replay complete direct geometric selector trees.

The hint generator starts with the empty selection. The verifier considers
every original option in each chosen row and recomputes geometric reasons
for omissions. Neither stage reads a list of candidate positive selections.
"""
import argparse
from hashlib import sha256
import lzma
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from p05_upper_rows import actual_table, raw

HERE = Path(__file__).resolve().parent
TABLES = {
    "p1_4": (414, "014b6665a5e939a494be0fac01fca2334fa69fa738918d4c50572036fb0cf720"),
    "p2_5": (366, "46db346a6f08477e0259a1a8880cc63c1346dce5acf2f8af86f850ef5c156142"),
}


def replay(name, work, regenerate, python):
    width, digest = TABLES[name]
    packed = (HERE / f"direct_upper_{name}.bin.xz").read_bytes()
    if sha256(packed).hexdigest() != digest:
        raise ValueError(f"unexpected certificate bytes for {name}")
    data = lzma.decompress(packed)
    rawfile = work / (name + ".bin")
    rawfile.write_bytes(data)
    cc = os.environ.get("CXX", "c++")
    def build(source, executable, *extra):
        subprocess.run([cc, "-O3", "-std=c++17", *extra, str(HERE/source), "-o", str(executable)], check=True)
    if regenerate:
        from trivial_search import decoded
        exe = work / "generate"
        build("p05_upper_hints.cpp", exe)
        new = work / (name + ".rebuilt")
        subprocess.run([str(exe), str(new)], input=raw(decoded(name)), check=True)
        if new.read_bytes() != data:
            raise ValueError(f"direct search produced different row hints for {name}")
    check = work / ("check_" + name)
    build("p05_upper_check.cpp", check, f"-DUPPER_OPTION_COUNT={width}")
    print(name, len(packed), "compressed bytes", flush=True)
    subprocess.run([str(check), str(rawfile)], input=raw(actual_table(name)), check=True)
    if python:
        from p05_upper_python import verify
        upper, stats = verify(data, breakdown=True, name=name)
        print(f"{name} independent Python upper {upper}", dict(stats), flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("tables", choices=list(TABLES), nargs="+")
    p.add_argument("--regenerate", action="store_true")
    p.add_argument("--python", action="store_true")
    args = p.parse_args()
    with TemporaryDirectory(prefix="geometry-rows-") as tmp:
        for name in args.tables:
            replay(name, Path(tmp), args.regenerate, args.python)
