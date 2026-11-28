"""Reproduce the exact integer rows in ResidueFanTables.lean from the six mirrors.

Enumerate normalized rational matrices by breadth-first search, multiplying on
the left. For each nonidentity matrix, solve the pulled-back wall equation as
four rational equations in three coefficients. Lean independently checks every
integer transition and every sign certificate used by the local fan proof.
"""

import argparse
from dataclasses import dataclass
from fractions import Fraction
from itertools import product
from pathlib import Path


ROWS = (
    (-7, -4, -4, 3), (-9, 0, 0, 3), (-6, -6, 3, 3),
    (0, 3, 3, 0), (3, -3, 0, 0), (0, 3, -3, 0),
)
AXES = range(4)
CORNERS = sorted(tuple(sorted(triple))
                 for triple in product((0, 3), (1, 4), (2, 5)))
IDENTITY = tuple(tuple(Fraction(i == j) for j in AXES) for i in AXES)
TARGET = Path(__file__).with_name("ResidueFanTables.lean")


@dataclass(frozen=True)
class Entry:
    matrix: tuple
    word: tuple
    following: tuple
    coefficients: tuple


def integer(x):
    if x.denominator != 1:
        raise ValueError(f"Expected an integer certificate coefficient; obtained {x}")
    return x.numerator


def reflection(row):
    offset = (-row[0], -row[1], -row[2], 7 * row[3])
    return tuple(tuple(IDENTITY[i][j] + Fraction(offset[i] * row[j], 9)
                       for j in AXES) for i in AXES)


def multiply(left, right):
    return tuple(tuple(sum(left[i][k] * right[k][j] for k in AXES)
                       for j in AXES) for i in AXES)


def root_coefficients(corner, front, matrix):
    """Solve -row[front] * (9 * normalized matrix) = sum c[k] row[k]."""
    equations = []
    for j in AXES:
        target = -sum(ROWS[corner[front]][k] * matrix[k][j] for k in AXES)
        equations.append([Fraction(ROWS[i][j]) for i in corner] + [target])
    for column in range(3):
        pivot = next(i for i in range(column, 4) if equations[i][column])
        equations[column], equations[pivot] = equations[pivot], equations[column]
        divisor = equations[column][column]
        equations[column] = [x / divisor for x in equations[column]]
        for i in AXES:
            if i != column:
                factor = equations[i][column]
                equations[i] = [x - factor * y for x, y in zip(equations[i], equations[column])]
    if any(equations[3]):
        raise ValueError("Inconsistent wall equations")
    coeff = tuple(integer(equations[i][3]) for i in range(3))
    if min(coeff) < 0:
        raise ValueError("A claimed shortening reflection does not have negative pullback")
    return coeff


def enumerate_corner(corner):
    generators = [reflection(ROWS[k]) for k in corner]
    frontier = [(IDENTITY, ())]
    index = {IDENTITY: 0}
    entries = []
    for normalized, word in frontier:
        following = []
        for i, generator in enumerate(generators):
            image = multiply(generator, normalized)
            if image not in index:
                index[image] = len(frontier)
                frontier.append((image, (i, *word)))
            following.append(index[image])
        matrix = tuple(tuple(integer(9 * x) for x in row) for row in normalized)
        coefficients = root_coefficients(corner, word[0], matrix) if word else (0, 0, 0)
        entries.append(Entry(matrix, word, tuple(following), coefficients))
    return entries


def comma(values):
    return ",".join(map(str, values))


def lean_entry(entry):
    matrix = ",".join(f"#[{comma(row)}]" for row in entry.matrix)
    down = entry.word[0] if entry.word else 0
    return (f"⟨SiteSolids.matrix #[{matrix}], [{comma(entry.word)}], "
            f"![{comma(entry.following)}], {down}, ![{comma(entry.coefficients)}]⟩")


def generated_data():
    tables = [enumerate_corner(corner) for corner in CORNERS]
    blocks = []
    for i, table in enumerate(tables):
        entries = ",\n  ".join(map(lean_entry, table))
        blocks.append(f"private def table{i} : Array Entry := #[\n  {entries}]")
    names = comma(f"table{i}" for i in range(len(tables)))
    blocks.append("def entry (c : Fin 8) (a : Fin 24) : Entry :=\n"
                  f"  let t := ![{names}] c\n"
                  f"  t[a.val]?.getD ({lean_entry(tables[0][0])})")
    return "\n\n".join(blocks), [len(table) for table in tables]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare the static rows without writing")
    args = parser.parse_args()
    source = TARGET.read_text()
    start = source.index("private def table0 :")
    end = source.index("\n\ndef transitions", start)
    block, sizes = generated_data()
    if args.check:
        if source[start:end] != block:
            raise SystemExit(f"{TARGET.name} differs from the generated corner rows")
        print(f"Matched {TARGET.name}: {sizes}")
    else:
        TARGET.write_text(source[:start] + block + source[end:])


if __name__ == "__main__":
    main()
