"""Find exact root-frame congruences from the six original integer face lists.

The trace ordering is used only to produce witnesses. The Lean check rereads
the actual target masks, face rows and original Links.vs*/fs* constants.
"""
import argparse
from collections import Counter
from itertools import permutations
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from audit_geometry import CAPSETS, coordinates, dot, faces
from local_fan_trace import Search


def vec(x):
    return "(" + ",".join(map(str, x)) + ")"


def congruences():
    search = Search()
    search.finish()
    def scaled(v):
        return tuple((11475 // v[3]) * a for a in v[:3])
    packet = [tuple(scaled(p) for p in f) for f, _, _ in search.faces]
    lookup = {frozenset(f): i for i, f in enumerate(packet)}
    candidates = {}
    for cls, caps in enumerate(CAPSETS):
        pts = coordinates(caps)
        fs = faces(pts)
        for root in fs:
            if any(dot(pts[i], pts[j]) != 72 for i, j in permutations(root, 2)):
                continue
            for order in permutations(root):
                A = [pts[i] for i in order]
                B = tuple(tuple(2 * sum(v[k] for v in A) - 5 * a[k] for k in range(3)) for a in A)
                assert all(dot(a,b) == 225*(i==j) for i,a in enumerate(B) for j,b in enumerate(B))
                image = [tuple(255*dot(row, v) for row in B) for v in pts]
                found = []
                for idx, face in enumerate(fs):
                    triplet = tuple(image[k] for k in face)
                    row = lookup.get(frozenset(triplet))
                    if row is None:
                        break
                    perm = tuple(triplet.index(p) for p in packet[row])
                    found.append((row, idx, perm))
                if len(found) == 56:
                    key = frozenset(row for row, _, _ in found)
                    if key in candidates and candidates[key][0] != cls:
                        raise ValueError("A target was matched by two archive classes")
                    candidates.setdefault(key,(cls,B,sorted(found)))
    answer = [candidates[frozenset(ids)] for ids in search.solutions]
    if len(answer) != 35 or len({a for a, _, _ in answer}) != 6:
        raise ValueError("Unexpected archive coverage")
    return answer


def emit(work):
    work.mkdir(parents=True, exist_ok=True)
    rows = congruences()
    witnesses = []
    for i, (c,B,matches) in enumerate(rows):
        fmt = lambda row: "⟨"+",".join(map(str,[row[0],row[1],*row[2]]))+"⟩"
        ms = "[" + ",".join(fmt(z) for z in matches)+"]"
        witnesses.append(f"def wit{i} : Witness := ⟨{c},({','.join(vec(p) for p in B)}),{ms}⟩")
    ns = "Census.Geometry.Recovery.SiteSphere.ArchiveLink"
    base = "import LocalFanMetricData\nimport LocalFanArchiveCheck\n\nnamespace "+ns+"\nopen Census.LocalFanTrace.Packet\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nset_option Elab.async false\n"
    for i,w in enumerate(witnesses):
        (work/f"LocalFanArchive{i:02}.lean").write_text(base+w+"\n"+f"theorem verify{i} : test packet PAt 732 (packet.target {i}) wit{i}=true := by decide +kernel\n"+"end "+ns+"\n")
    agg = "import GeometricLocalFanArchive\n"+"".join(f"import LocalFanArchive{i:02}\n" for i in range(35))+"\nnamespace "+ns+"\nopen Census.LocalFanTrace.Packet\n"
    agg += "set_option maxRecDepth 100000\nset_option maxHeartbeats 0\nset_option Elab.async false\n"
    agg += "def classOf (i : Fin 35) : Fin 6 := !["+ ",".join(str(c) for c,_,_ in rows)+"] i\n"
    agg += "theorem class_counts (c : Fin 6) : ((List.finRange 35).filter (fun i=>classOf i==c)).length=![8,12,8,4,1,2] c := by revert c; decide +kernel\n"
    agg += "theorem class_surjective : Function.Surjective classOf := by unfold Function.Surjective; decide +kernel\n"
    agg += "theorem target_of_class (i : Fin 35) : ∃ R : Triple ≃ₗ[ℝ] Triple, (∀ x y, dot (R x) (R y)=dot x y) ∧ targetTriangles packet PAt 732 (packet.target i.val)=(fun C : Set Triple => R '' C) '' originalTriangles (classOf i) := by\n  fin_cases i\n"
    agg += "".join(f"  · exact congruence_class verify{i}\n" for i in range(35))
    agg += "theorem archived_target (i : Fin 35) : ∃ c : Fin 6, ∃ R : Triple ≃ₗ[ℝ] Triple, (∀ x y, dot (R x) (R y)=dot x y) ∧ targetTriangles packet PAt 732 (packet.target i.val)=(fun C : Set Triple => R '' C) '' originalTriangles c := ⟨classOf i,target_of_class i⟩\n#print axioms archived_target\n#print axioms class_counts\nend "+ns+"\n"
    (work/"LocalFanArchiveResult.lean").write_text(agg)
    print("35 targets, archive multiplicities in class order:", [Counter(c for c,_,_ in rows)[i] for i in range(6)])
    print("Target archive indices:", [c for c,_,_ in rows])

if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--work", type=Path, required=True)
    emit(ap.parse_args().work)
