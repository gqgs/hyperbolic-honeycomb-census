"""Produce shortest rooted flags realizing each of the thirty directed edge rays."""
import argparse
from collections import deque
from pathlib import Path

from one_cap_frames import Geometry, CAPSETS, Problem, frames
from one_cap_residues import residues, primitive_vector, transform
from one_cap_residue_tables import definition


def generate():
    geo = Geometry(CAPSETS[0])
    prob = Problem(geo, geo.group)
    corners, nexts, shifts = frames()
    rows = residues(corners, nexts, shifts, 0, 0)[0].rows
    assert rows == residues(corners, nexts, shifts, 1, 0)[0].rows
    words, queue = {0: []}, deque([0])
    while queue:
        i = queue.popleft()
        for r in (1, 2, 3):
            j = rows[i].next[r]
            if j not in words:
                words[j] = words[i] + [r]
                queue.append(j)
    rays = [primitive_vector((*p, 24)) for p in geo.pts]
    canonical = [geo.flags[f][0] for f in prob.reps]
    selected = [next(i for i, u in enumerate(rows) if
                     transform(u.frame, rays[canonical[u.state]]) == v) for v in rays]
    targets = []
    for e in range(2):
        mixed = []
        for d, i in enumerate(selected):
            u = rows[i]
            step = shifts[e][u.state][0]
            dest = canonical[nexts[e][u.state][0]]
            assert transform(u.frame, transform(step, (0, 0, 0, 1))) == rays[d]
            assert transform(u.frame, transform(step, rays[dest])) == (0, 0, 0, 1)
            ends = [tuple(-x for x in geo.pts[t]) in geo.pts for t in (d, dest)]
            if ends[0] != ends[1]:
                mixed.append(d)
            targets.append(dest)
        assert mixed == ([], [1,8,9,12,24,27])[e]
    return "\n".join(["import OneCapRootChecks", "namespace Census.OneCap.Straight",
        "-- Root flag representatives for the intrinsic edge-continuation test.",
        definition("dirPaths", "(List (Fin 4))",
                   ["[" + ",".join(map(str, words[i])) + "]" for i in selected], 1),
        definition("nativeDirs", "(Fin 30)", [canonical[rows[i].state] for i in selected]),
        definition("backDirs", "(Fin 30)", targets), "end Census.OneCap.Straight", ""])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    path = Path(__file__).with_name("OneCapStraightData.lean")
    body = generate()
    if args.check:
        if path.read_text() != body:
            raise SystemExit(f"{path.name} differs")
        print("Matched", path.name)
    else:
        path.write_text(body)
