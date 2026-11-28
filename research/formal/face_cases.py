"""Identify transformed model sites and check exposed-face contacts in each site star."""

from collections import Counter
from itertools import product
from math import gcd

from generate import CAPSETS, HERE
from audit_geometry import cross, dot, sub, coordinates, faces
from solid_cases import placement, solids


def model_sites(kind):
    tet = [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]
    if kind == "tetra":
        return 5, tet
    if kind == "truncatedTetra":
        return 9, [
            tuple(2 * x + y for x, y in zip(a, b)) for a in tet for b in tet if a != b
        ]
    return 6, [v for v in product(range(-2, 3), repeat=3) if dot(v, v) == 5]


def keys_and_rows(caps, frames):
    vs = coordinates(caps)
    planes = []
    groups = []
    for ids in faces(vs):
        tri = [vs[i] for i in ids]
        n = cross(sub(tri[1], tri[0]), sub(tri[2], tri[0]))
        h = dot(n, tri[0])
        if h < 0:
            n, h = tuple(-x for x in n), -h
        planes.append((n, h))
        kind, m, _, _ = placement(tri, frames)
        d, sites = model_sites(kind)
        points = []
        for z in sites:
            q = tuple(dot(row, (*z, d)) for row in m)
            g = gcd(*q)
            points.append(tuple(x // g for x in q))
        groups.append(points)
    pooled = sorted({q for points in groups for q in points})
    indices = {q: i for i, q in enumerate(pooled)}
    histogram = Counter()
    for i, points in enumerate(groups):
        n, h = planes[i]
        for j, (m, k) in enumerate(planes):
            if i == j:
                continue
            face = {q for q in points if dot(n, q) * k == dot(m, q) * h}
            assert face == set(points).intersection(groups[j])
            if i < j:
                histogram[len(face)] += 1
    assert len(pooled) < 1024
    return pooled, [[indices[q] for q in points] for points in groups], histogram


def emit():
    out = HERE / "FaceCases"
    out.mkdir(exist_ok=True)
    frames = solids()
    opts = "set_option maxHeartbeats 0\nset_option maxRecDepth 100000\nnamespace Census.SiteSolids\n"
    for c, caps in enumerate(CAPSETS):
        pooled, rows, _ = keys_and_rows(caps, frames)
        assert all(-128 <= x < 896 for q in pooled for x in q)
        packed_keys = [
            sum((v + 128) << (10 * j) for j, v in enumerate(q)) for q in pooled
        ]
        keys = ",".join(
            str(sum(v << (40 * j) for j, v in enumerate(packed_keys[i : i + 16])))
            for i in range(0, len(packed_keys), 16)
        )
        packs = ",".join(
            str(sum(x << (10 * j) for j, x in enumerate(row))) for row in rows
        )
        s = f"import SolidCases.Case{c}\nimport FaceReality\n" + opts
        s += f"def keys{c} : Array Nat := #[{keys}]\n"
        s += f"def rows{c} : Array Nat := #[{packs}]\n"
        s += f"def faceTable{c} := decodeSites setup{c} keys{c} rows{c}\n"

        (out / f"Data{c}.lean").write_text(s + "end Census.SiteSolids\n")
        mods = []
        for first in range(0, 56, 7):
            mod = f"M{c}_{first // 7}"
            mods.append(mod)
            s = f"import FaceCases.Data{c}\n" + opts
            for i in range(first, first + 7):
                s += f"theorem xy{c}_{i} : faceTable{c}.coords setup{c} {i} = true := by decide +kernel\n"
                s += f"theorem row{c}_{i} : (List.finRange 56).all (faceTable{c}.agrees setup{c}.fan {i}) = true := by decide +kernel\n"
            (out / f"{mod}.lean").write_text(s + "end Census.SiteSolids\n")
        s = "".join(f"import FaceCases.{m}\n" for m in mods) + opts
        s += f"theorem faces{c} : FaceStar setup{c} := by\n"
        s += f"  have coordinates (i : Fin 56) : faceTable{c}.coords setup{c} i = true := by\n    fin_cases i\n"
        s += "".join(f"    · exact xy{c}_{i}\n" for i in range(56))
        s += f"  apply fullStar faceTable{c} coordinates _\n"
        s += f"    (certify setup{c} forward{c} backward{c} products{c} seeds{c}) SiteFan.cert{c}\n"
        s += f"  have rows (i : Fin 56) : (List.finRange 56).all (faceTable{c}.agrees setup{c}.fan i) = true := by\n    fin_cases i\n"
        s += "".join(f"    · exact row{c}_{i}\n" for i in range(56))
        s += "  exact fun i j => List.all_eq_true.mp (rows i) j (List.mem_finRange j)\n"
        (out / f"Case{c}.lean").write_text(
            s + f"#print axioms faces{c}\nend Census.SiteSolids\n"
        )


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--contacts",
        action="store_true",
        help="print exact common-vertex counts for pairs of complete cells",
    )
    if parser.parse_args().contacts:
        print("case sites pairs/1 pairs/2 pairs/3 pairs/4 pairs/6")
        frames = solids()
        for case, caps in enumerate(CAPSETS):
            keys, _, counts = keys_and_rows(caps, frames)
            assert set(counts) == {1, 2, 3, 4, 6} and sum(counts.values()) == 1540
            print(case, len(keys), *(counts[k] for k in (1, 2, 3, 4, 6)))
    else:
        emit()
