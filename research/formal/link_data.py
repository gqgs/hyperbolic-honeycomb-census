"""Six explicit integer sphere witnesses, independently verified by Lean predicates."""

from generate import CAPSETS, HERE, cross, dot, literal

from audit_geometry import coordinates, faces, sub


def vector(p):
    return "(" + ",".join(map(str, p)) + ")"


def emit():
    lines = [
        "import Links",
        "set_option maxHeartbeats 0",
        "set_option maxRecDepth 100000",
        "namespace Census.Links",
    ]
    for c, caps in enumerate(CAPSETS):
        pts = coordinates(caps)
        rows = []
        for a, b, d in faces(pts):
            v = cross(sub(pts[b], pts[a]), sub(pts[d], pts[a]))
            k = dot(pts[a], v)
            if k < 0:
                v = tuple(-x for x in v)
                k = -k
            rows.append(f"⟨{a},{b},{d},{vector(v)},{k}⟩")
        lines.extend(
            [
                f"def vs{c} : Array V := #" + literal(map(vector, pts)),
                f"def fs{c} : List Face := " + literal(rows),
                f"theorem sphere{c} : sphere vs{c} = true := by decide +kernel",
                f"theorem supporting{c} : fs{c}.all (support vs{c}) = true := by decide +kernel",
                f"theorem counts{c} : inventory vs{c} fs{c} = true := by decide +kernel",
                f"theorem closed{c} : incidence fs{c} = true := by decide +kernel",
            ]
        )
    lines += [
        "#print axioms sphere0",
        "#print axioms supporting0",
        "#print axioms counts0",
        "#print axioms closed0",
        "end Census.Links",
    ]
    (HERE / "LinkData.lean").write_text("\n".join(lines) + "\n")


if __name__ == "__main__":
    emit()
