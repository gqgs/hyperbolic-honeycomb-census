"""Emit the original, absolute-ID signed clause bank from the pinned upper packet."""
import argparse
from dataclasses import dataclass
from hashlib import sha256
import json
import lzma
from pathlib import Path

HERE = Path(__file__).resolve().parent
@dataclass(frozen=True)
class InputTable:
    name: str
    prefix: str
    clauses: int
    options: int
    first_width: int

    @property
    def namespace(self):
        return f"Census.{self.prefix}UpperChunks"


THREE = InputTable("p2_5", "P25", 54960, 366, 306)
ADJACENT = InputTable("p1_4", "P14", 67557, 414, 366)
INPUT_TABLES = {t.name:t for t in (THREE,ADJACENT)}
SIZE = 128


def read_original(packet, table=THREE):
    name = table.name + ".inputs.xz"
    hashes = dict(
        (line.split()[1], line.split()[0]) for line in (HERE / "trivial_search_upper.sha256").read_text().splitlines())
    data = (packet / name).read_bytes()
    if sha256(data).hexdigest() != hashes[name]:
        raise ValueError(f"Unexpected {name} digest")
    rows = []
    seen = set()
    for line in lzma.decompress(data).splitlines():
        raw, kind, hint = json.loads(line)
        codes = tuple(2 * (abs(k) - 1) + int(k > 0) for k in raw)
        if kind not in {"row", "clash", "path"} or not codes or min(codes)<0 or max(codes)>=2*table.options:
            raise ValueError("Input outside original selector semantics")
        mask = frozenset(codes)
        if mask in seen:
            continue
        seen.add(mask)
        rows.append((codes, kind, hint))
    if len(rows) != table.clauses:
        raise ValueError("Unexpected original dictionary size")
    return rows


def balanced(keys, values):
    if len(keys) == 1:
        return values[0]
    mid = len(keys) // 2
    return (f"(if j < {keys[mid]} then {balanced(keys[:mid], values[:mid])}"
            f" else {balanced(keys[mid:], values[mid:])})")


def output_bank(out, rows, table=THREE):
    out.mkdir(parents=True, exist_ok=True)
    codes = [len(xs) + sum(x << (6 + 10*k) for k,x in enumerate(xs)) for xs,_,_ in rows]
    pages = []
    for start in range(0, len(rows), SIZE):
        width = table.first_width if start == 0 else 66
        block = codes[start:start+SIZE]
        if any(v >= 1 << width for v in block):
            raise ValueError("Clause record too wide")
        pages.append(hex(sum(v << (width*k) for k,v in enumerate(block))))
    keys = list(range(len(pages)))
    text = ["import BitRupLanes", "", f"namespace {table.namespace}", "set_option maxRecDepth 100000",
            "", "/-- Pinned packet input IDs, with ordered literals in 10-bit digits. -/",
            "private def originalPage (j : Nat) : Nat :=", "  " + balanced(keys, pages), "",
            "def originalCode (i : Nat) : Nat :=",
            f"  let width := if i < 128 then {table.first_width} else 66",
            "  (originalPage (i / 128) >>> (width * (i % 128))) % 2^width", "",
            "def original (i : Nat) : List Nat :=",
            "  let w := originalCode i",
            "  BitRup.Lanes.digits 1024 (w % 64) (w / 64)", "",
            f"end {table.namespace}", ""]
    src = out / (table.prefix + "UpperOriginalData.lean")
    content = "\n".join(text)
    if not src.is_file() or src.read_text() != content:
        src.write_text(content)
    print(f"{len(rows)} original clauses; {len(pages)} pages; {sha256(src.read_bytes()).hexdigest()}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("packet", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--table", choices=INPUT_TABLES, default=THREE.name)
    args = parser.parse_args()
    table = INPUT_TABLES[args.table]
    output_bank(args.out, read_original(args.packet,table),table)
