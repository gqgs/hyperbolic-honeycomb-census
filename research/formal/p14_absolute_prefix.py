"""Rebuild the first 1,024 adjacent-cap absolute CRUP rows from the signed release."""
import argparse
from hashlib import sha256
import json
import lzma
import re
from pathlib import Path

from archive_positive import compile_modules, write
from bit_rup_shared import packfun
from p25_original import ADJACENT, read_original
from trivial_search_trim_upper import Reader

HERE = Path(__file__).resolve().parent
COUNT = 1024
START = ADJACENT.clauses
NS = "Census.P14Absolute.Prefix"
BASE = "P14AbsoluteFirst"


def mask(xs):
    return sum(1 << x for x in set(xs))


def trace(packet):
    path = packet / "p1_4.rup.xz"
    expected = dict((n, d) for d, n in (l.split() for l in
        (HERE / "trivial_search_upper.sha256").read_text().splitlines()))
    data = path.read_bytes()
    if sha256(data).hexdigest() != expected[path.name]:
        raise ValueError("unexpected CRUP1 digest")
    return Reader(lzma.decompress(data), b"CRUP1")


def profile(packet):
    """Stream field bounds, without rechecking learned implications."""
    source = trace(packet)
    n = late = max_unit = max_final = max_refs = max_lit = 0
    first = None
    while source.pos < len(source.data):
        xs = source.seq()
        refs = source.seq()
        if not refs or max(refs) >= START + n:
            raise ValueError("invalid absolute reference")
        max_unit = max(max_unit, max(refs[:-1], default=0))
        max_final = max(max_final, refs[-1])
        max_refs = max(max_refs, len(refs))
        max_lit = max(max_lit, max(xs, default=0))
        if refs[-1] >= (1 << 20):
            late += 1
            if first is None:
                first = (START + n, refs[-1])
        n += 1
    print(json.dumps(dict(rows=n, conflict_overflows=late, first_overflow=first,
        max_unit=max_unit, max_final=max_final, max_refs=max_refs, max_literal=max_lit),
        sort_keys=True), flush=True)


def prefix(packet):
    original = read_original(packet, ADJACENT)
    masks = [mask(xs) for xs, _, _ in original]
    source = trace(packet)
    rows, units, finals = [], [], []
    originals_used, learned_used = set(), set()
    references = 0
    for i in range(START, START + COUNT):
        xs, refs = source.seq(), source.seq()
        if len(xs) >= 256 or any(x >= 2 * ADJACENT.options for x in xs):
            raise ValueError(f"bad clause at {i}")
        if not refs or len(refs) > 256 or max(refs) >= i:
            raise ValueError(f"bad absolute reference at {i}")
        target = mask(xs)
        conflict = target
        code = 0
        for j, ref in enumerate(refs[:-1]):
            diff = masks[ref] & ~target
            if diff == 0 or diff & (diff - 1):
                raise ValueError(f"not an independent unit at {i}, reference {ref}")
            literal = diff.bit_length() - 1
            pair = (ref << 10) + literal
            if literal >= 2 * ADJACENT.options or pair >= (1 << 32):
                raise ValueError(f"unit field overflow at {i}")
            code |= pair << (32 * j)
            conflict |= 1 << (literal ^ 1)
        if masks[refs[-1]] & ~conflict:
            raise ValueError(f"no final conflict at {i}")
        units.append(len(refs) - 1 + (code << 8))
        # Independent Nat field. No bit budget or truncation of the absolute ID.
        finals.append(refs[-1])
        rows.append(len(xs) + sum(x << (8 + 10*j) for j, x in enumerate(xs)))
        masks.append(target)
        references += len(refs)
        for j in refs:
            (originals_used if j < START else learned_used).add(j)
    print(json.dumps(dict(rows=COUNT, start=START, end_exclusive=START+COUNT,
        original_refs_distinct=len(originals_used), last_original=max(originals_used),
        learned_refs_distinct=len(learned_used), total_refs=references,
        prefix_bytes=source.pos, prefix_sha256=sha256(source.data[:source.pos]).hexdigest()),
        sort_keys=True), flush=True)
    return rows, units, finals


def check_readback(path, packet):
    """Independently decode the printed balanced pages and compare both ordered
    signed rows and original absolute antecedent lists to CRUP1."""
    source = trace(packet)
    definitions = path.read_text().splitlines()
    def lookup(name):
        marker = f"private def {name}Pages (j : Nat) : Nat × Nat := "
        expr, = [s[len(marker):] for s in definitions if s.startswith(marker)]
        decoder = (f"def {name} (j : Nat) := let d:={name}Pages (j/16); "
                   "(d.2 >>> (d.1*(j%16))) % (1 <<< d.1)")
        if decoder not in definitions:
            raise ValueError("changed printed decoder for " + name)
        def parse(offset):
            leaf = re.compile(r"\((\d+), (0x[0-9a-f]+)\)").match(expr, offset)
            if leaf:
                return (int(leaf[1]), int(leaf[2], 16)), leaf.end()
            branch = re.compile(r"\(if j < (\d+) then ").match(expr, offset)
            if not branch:
                raise ValueError("unrecognized packed table")
            left, pos = parse(branch.end())
            if not expr.startswith(" else ", pos):
                raise ValueError("bad table branch")
            right, pos = parse(pos + 6)
            if expr[pos] != ")":
                raise ValueError("bad table end")
            return (int(branch[1]), left, right), pos+1
        tree, stop = parse(0)
        if stop != len(expr):
            raise ValueError("trailing packed input")
        def value(index):
            t = tree
            while len(t) == 3:
                t = t[1] if index//16 < t[0] else t[2]
            width, blob = t
            return (blob >> (width*(index%16))) % (1 << width)
        return value
    learned, packed, conflict = map(lookup, ("learned", "units", "conflicts"))
    for i in range(COUNT):
        c, h = learned(i), packed(i)
        xs = [(c >> (8+10*k)) % 1024 for k in range(c % 256)]
        refs = [((h >> (8+32*k)) % (1<<32)) // 1024 for k in range(h % 256)]
        refs.append(conflict(i))
        if xs != source.seq() or refs != source.seq():
            raise ValueError(f"printed certificate differs from absolute CRUP1 row {START+i}")
    print("read back all ordered signed targets and absolute references", flush=True)


def generate(out, packet):
    rows, units, finals = prefix(packet)
    out.mkdir(parents=True, exist_ok=True)
    modules = []

    def emit(suffix, imports, lines):
        name = BASE + suffix
        text = "\n".join([*("import " + m for m in imports), "", "namespace " + NS,
            "open Census.BitRup", "set_option maxHeartbeats 0", "set_option maxRecDepth 150000",
            *lines, "end " + NS, ""])
        write(out / (name + ".lean"), text)
        modules.append(name)
        return name

    data = emit("Data", ["P14AbsolutePrefix"], [*packfun("learned", rows),
        *packfun("units", units), *packfun("conflicts", finals),
        "def test := step learned units conflicts"])
    check_readback(out/(data+".lean"), packet)
    all_checks = []
    pieces = []
    for offset in range(0, COUNT, 128):
        lines = []
        for j in range(START+offset, START+offset+128, 16):
            ident = f"step{j}"
            lines.append(f"theorem {ident} : Lanes.segment test {j} 16=true := by decide +kernel")
            pieces.append((j, 16, ident))
        all_checks.append(emit(f"Block{offset//128:02}", [data], lines))
    joins = []
    while len(pieces) > 1:
        combined = []
        for (i, n, a), (j, m, b) in zip(pieces[::2], pieces[1::2], strict=True):
            if j != i+n:
                raise ValueError("nonconsecutive spans")
            ident = f"joined{i}_{n+m}"
            joins.append(f"theorem {ident} : Lanes.segment test {i} {n+m}=true := "
                f"Lanes.segment_join test {i} {n} {m} {a} {b}")
            combined.append((i, n+m, ident))
        pieces = combined
    root = pieces[0][2]
    bank = emit("Checks", all_checks, [*joins,
        f"theorem closed {{p : Problem}} (h : TrivialUpperTree.Universal p P14UpperChunks.original {START}) :",
        f"    TrivialUpperTree.Universal p (row learned) {START+COUNT} :=",
        f"  extend learned units conflicts {COUNT} h {root}", "#print axioms closed"])
    final = emit("Marked", [bank, "P14UpperOriginal"], [
        f"theorem selectors : TrivialUpperTree.Universal p1_4 (row learned) {START+COUNT} :=",
        "  closed P14UpperChunks.original_valid", "#print axioms selectors"])
    manifest = "".join(sha256((out/(mod+".lean")).read_bytes()).hexdigest()
        + "  " + mod + ".lean\n" for mod in sorted(modules))
    write(out / "p14-absolute-prefix.sha256", manifest)
    print("generated source manifest", sha256(manifest.encode()).hexdigest(), flush=True)
    return modules


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("packet", type=Path)
    cli.add_argument("output", type=Path)
    cli.add_argument("--build", action="store_true")
    cli.add_argument("--marked", action="store_true", help="instantiate P14UpperOriginal.original_valid")
    cli.add_argument("--profile", action="store_true", help="also scan field widths throughout CRUP1")
    cli.add_argument("--dependency", action="append", default=[], type=Path)
    cli.add_argument("--resume", action="store_true")
    cli.add_argument("--rss-kib", type=int, default=970000)
    args = cli.parse_args()
    out = args.output.resolve()
    if args.profile:
        profile(args.packet)
    mods = generate(out, args.packet)
    if args.build:
        keep = mods if args.marked else mods[:-1]
        deps = [p.resolve() for p in args.dependency]
        todo = []
        seen = set()
        def visit(mod):
            if mod in seen or mod.split(".")[0] in {"Init", "Lean", "Std"}:
                return
            seen.add(mod)
            if mod not in keep and mod != "P14AbsolutePrefix" and any(
                    (d/(mod+".olean")).is_file() for d in deps):
                return
            rel = Path(*mod.split(".")).with_suffix(".lean")
            src = next((d/rel for d in (out, HERE, *deps) if (d/rel).is_file()), None)
            if src is None:
                raise FileNotFoundError(f"{mod}: supply the original bank using --dependency")
            for dep in re.findall(r"^import (\S+)$", src.read_text(), re.M):
                visit(dep)
            todo.append(mod)
        for mod in keep:
            visit(mod)
        compile_modules(out, HERE, todo, deps, args.rss_kib, args.resume, source_dirs=deps)


if __name__ == "__main__":
    main()
