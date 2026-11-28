"""Regenerate the full-link to named-state projections used by ForcedPhysicalCases."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from audit_geometry import CAPSETS, Geometry, Problem


def build():
    lines = ["import LocalLinkData", "import Tables", "", "namespace Census.LocalLinkTables"]
    for case in (4, 5):
        geometry = Geometry(CAPSETS[case])
        projection = Problem(geometry, geometry.group).orbit
        packed = sum(state << (9 * i) for i, state in enumerate(projection))
        lines.extend([
            f"private def orbitWord{case} : Nat := {packed:#x}",
            f"def forcedRow{case} (x : Flag) : Fin p{case}_0.n := Fin.ofNat {max(projection) + 1} (slot orbitWord{case} x.val)",
        ])
    lines.append("def forcedLower : Case → Nat := fun c => if c.val < 4 then 15 else if c.val = 4 then 7 else 14")
    seeds = []
    for case in range(6):
        g = Geometry(CAPSETS[case])
        def tag_at(i, ranks):
            for r in ranks:
                i = (g.s2, g.s3)[r - 2][i]
            return g.tags[i]
        first = {}
        for i in range(336):
            code = tuple(tag_at(i, w) for w in ((), (3, 2, 3), (2, 3)))
            first.setdefault(code, i)
        lower = 15 if case < 4 else (7 if case == 4 else 14)
        rows = list(first.values())[:lower]
        assert len(rows) == lower
        seeds.append(sum(i << (9 * j) for j, i in enumerate(rows)))
    lines.append("private def testRows : Array Nat := #[" + ",".join(map(hex, seeds)) + "]")
    lines.append("def forcedWitness (c : Case) (j : Fin (forcedLower c)) : Flag := Fin.ofNat 336 (slot (testRows[c.val]!) j.val)")
    return "\n".join(lines + ["end Census.LocalLinkTables", ""])


if __name__ == "__main__":
    content = build()
    target = HERE / "ForcedPhysicalData.lean"
    if sys.argv[1:] == ["--check"]:
        if content != target.read_text():
            raise SystemExit("forced physical projection has changed")
    elif not sys.argv[1:]:
        target.write_text(content)
    else:
        raise SystemExit("usage: python local_link_forced.py [--check]")
