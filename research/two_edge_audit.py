"""Distinguish the ten previous constructions by exact two-edge site coordinates."""
from itertools import combinations

from extension_pairings import pairings
from global_link_gluing import apply, chart_at, frame, lift
from link_flag_transport import Flags
from octant_regluings import regluings

EXPECTED = {(24,0,0,0,6):[], (21,3,0,3,3):[264],
            (18,6,1,4,1):[192,224,288,352,352,352],
            (15,9,3,3,0):[312], (12,12,6,0,0):[]}


def main():
    links = regluings()
    for hist, difference in EXPECTED.items():
        fl = Flags(links[hist][0])
        star = [(*v,8) for v in fl.verts]
        src = [fl.verts[i] for i in fl.ff[0]]
        rotations = [lift(frame(src,[fl.verts[g[i]] for i in fl.ff[0]])) for g in fl.group]
        sets = []
        for endpoint in pairings(fl):
            moves = [chart_at(fl,u,endpoint)[0] for u in range(len(star))]
            sites = {apply(g,v) for g in moves for v in star}
            assert len(sites) == 835
            # A root-preserving isometry must give one of these frame changes.
            assert all({apply(k,v) for v in sites} == sites for k in rotations)
            sets.append(sites)
        sizes = [len(a ^ b) for a,b in combinations(sets,2)]
        assert sizes == difference
        print(hist,'two-edge sites per example',835,'symmetric differences',sizes)


if __name__ == '__main__':
    main()
