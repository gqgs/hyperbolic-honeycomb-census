"""Encode actual model-site correspondences under the one-cap rank moves."""
import argparse
from pathlib import Path
from one_cap_frames import CAPSETS, Geometry, Problem, frames, primitive, dot, cross
from face_cases import model_sites, placement, solids
from audit_geometry import faces

def generate():
    geo=Geometry(CAPSETS[0])
    prob=Problem(geo,geo.group)
    all_faces=faces(geo.pts)
    cell_frames=solids()
    coords=[]
    supports=[]
    for f in prob.reps:
        ids=tuple(sorted(geo.flags[f]))
        assert ids in all_faces
        a,b,c=(geo.pts[x] for x in geo.flags[f])
        def orient(u,v,opposite):
            normal=cross(u,v)
            return tuple(n if dot(normal,opposite)<0 else -n for n in normal)
        ab,ac,bc=orient(a,b,c),orient(a,c,b),orient(b,c,a)
        supports.append([tuple(map(sum,zip(ab,ac,bc))),tuple(map(sum,zip(ab,ac))),ab,(0,0,0)])
        kind,mat,_,_=placement([geo.pts[x] for x in ids],cell_frames)
        d,vs=model_sites(kind)
        coords.append([primitive(dot(row,(*z,d)) for row in mat) for z in vs])
    corners,transitions,shifts=frames()
    codes=[]
    for e in range(2):
        for q in range(56):
            dest={v:j for j,v in enumerate(coords[q])}
            for r in range(4):
                src=transitions[e][q][r]
                index=[dest.get(primitive(dot(row,v) for row in shifts[e][q][r]),31) for v in coords[src]]
                if r<3:
                    assert sorted(index)==list(range(len(dest)))
                for j in range(4):
                    if j==r:
                        continue
                    image={primitive(dot(row,v) for row in shifts[e][q][r]) for v in coords[src]
                           if dot(supports[src][j],v[:3])==0}
                    target={v for v in coords[q] if dot(supports[q][j],v[:3])==0}
                    assert image==target
                if r==3:
                    assert all(dot(supports[q][2],tuple(dot(row,v) for row in shifts[e][q][r])[:3])>=0
                               for v in coords[src])
                    other=primitive(dot(row,corners[src][3]) for row in shifts[e][q][r])
                    assert dot(other[:3],supports[q][2])>0
                codes.append(sum(x<<(5*j) for j,x in enumerate(index)))
    return "\n".join(["import OneCapPhysicalRows","namespace Census.OneCap.Physical",
        "-- Five-bit target model-vertex indices; 31 denotes a nonshared vertex.",
        "def moveCodes : Array Nat := #[\n  "+",\n  ".join(",".join(map(str,codes[j:j+8])) for j in range(0,len(codes),8))+"]",
        "end Census.OneCap.Physical",""])
if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check",action="store_true"); args=parser.parse_args()
    target=Path(__file__).with_name("OneCapPhysicalMoveData.lean")
    body=generate()
    if args.check:
        if target.read_text()!=body: raise SystemExit(f"{target.name} differs")
        print("Matched",target.name)
    else: target.write_text(body)
