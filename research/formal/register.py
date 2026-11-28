"""Emit small kernel-reduction lemmas and combine them by proved interval joins."""

import lzma
from collections import defaultdict

from generate import (
    CAPSETS,
    HERE,
    ROOT,
    Geometry,
    Problem,
    cross,
    dot,
    literal,
    subgroups,
)


def tree(xs, op):
    if len(xs) == 1:
        return xs[0]
    mid = len(xs) // 2
    return op(tree(xs[:mid], op), tree(xs[mid:], op))


def plus(a, b):
    return f"({a} ++ {b})"


def emit():
    records = defaultdict(list)
    for line in lzma.decompress(
        (ROOT / "paper/witnesses.txt.xz").read_bytes()
    ).splitlines():
        c, g, *opts = map(int, line.split())
        records[c, g].append(sum(1 << i for i in opts))
    folder = HERE / "Register"
    folder.mkdir(exist_ok=True)
    totals = []
    for c, caps in enumerate(CAPSETS):
        geo = Geometry(caps)
        groups = [frozenset(geo.group)] if c >= 4 else subgroups(geo.group)
        for g, h in enumerate(groups):
            if (c, g) not in records:
                continue
            p = Problem(geo, h)

            def sign(f, geo=geo):
                x, y, z = (geo.pts[i] for i in geo.flags[f])
                return dot(x, cross(y, z)) > 0

            rev = any(sign(geo.action[k][0]) != sign(0) for k in h)
            bad = sum(
                1 << i
                for i, opt in enumerate(p.options)
                if rev or any(sign(p.reps[x]) == sign(p.reps[y]) for x, y in opt)
            )
            edges = sorted({sum(1 << (n - 1) for n in row) for row in p.rows})
            name = f"G{c}_{g}"
            vals = sorted(records[c, g])
            if len(vals) != len(set(vals)):
                raise ValueError(name)
            chunks = [vals[i : i + 40] for i in range(0, len(vals), 40)]
            m = f"m{c}_{g}"
            header = "import ArchiveFacts\nimport RuntimeData\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\nnamespace Census.Archive\n"
            lines = [
                header,
                f"def edges{name} : List Nat := {literal(edges)}",
                f"def bad{name} : Nat := {bad}",
            ]
            pc = lambda z, bad=bad: sum((v & bad) == 0 for v in z)
            for j, z in enumerate(chunks):
                lines += [
                    f"theorem ok{name}b{j} : Facts edges{name} bad{name} {m}b{j} {z[0]} {z[-1]} {len(z)} {pc(z)} := by",
                    "  apply blockFacts <;> decide +kernel",
                ]
            joined = tree(
                [f"ok{name}b{i}" for i in range(len(chunks))],
                lambda a, b: (
                    f"(Facts.join {a} {b} (by decide +kernel) (by decide +kernel) (by decide +kernel))"
                ),
            )
            lines += [
                f"theorem ok{name} : Facts edges{name} bad{name} {m} {vals[0]} {vals[-1]} {len(vals)} {pc(vals)} :=\n  {joined}",
                f"#print axioms ok{name}",
                "end Census.Archive",
            ]
            (folder / (name + ".lean")).write_text("\n".join(lines) + "\n")
            totals.append((name, m, len(vals), pc(vals)))
    lines = [
        *(f"import Register.{n}" for n, _, _, _ in totals),
        "namespace Census.Archive",
    ]
    length = " + ".join(f"{m}.length" for _, m, _, _ in totals)
    chirals = " + ".join(f"chiralCount bad{n} {m}" for n, m, _, _ in totals)
    for prop, expr, value, field in [
        ("registeredSize", length, 10242, "size"),
        ("registeredParity", chirals, 370, "parity"),
    ]:
        fields = ",".join(f"ok{n}.{field}" for n, _, _, _ in totals)
        lines += [
            f"theorem {prop} : {expr} = {value} := by",
            f"  rw [{fields}]",
            "#print axioms " + prop,
        ]
    tagged = [
        f"({m}.map (fun mask => ({n[1:].split('_')[0]}*16+{n.split('_')[1]},mask)))"
        for n, m, _, _ in totals
    ]
    lines += [
        "def records : List (Nat × Nat) := " + " ++ ".join(tagged),
        "theorem recordsLength : records.length = 10242 := by",
        "  simpa only [records,List.length_append,List.length_map,Nat.add_assoc] using registeredSize",
        "#print axioms recordsLength",
    ]
    lines += ["end Census.Archive"]
    (HERE / "RegisterTotals.lean").write_text("\n".join(lines) + "\n")


if __name__ == "__main__":
    emit()
