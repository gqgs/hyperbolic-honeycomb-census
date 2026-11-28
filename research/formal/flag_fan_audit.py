"""Exact tangent-fan, contact-gallery and coarse-solid audit for framed flag residues.

Inputs are untrusted finite lifts, with one full group-valued frame per label.
No floating point tests, angle sums, image truncations, or Voronoi assumption.
"""
from collections import Counter, defaultdict, deque
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations, product
from math import gcd, isqrt


def require(condition, message):
    if not condition:
        raise ValueError(message)


def dot(a, b):
    return sum(x*y for x,y in zip(a,b))


def cross(a, b):
    x,y,z = a
    u,v,w = b
    return (y*w-z*v, z*u-x*w, x*v-y*u)


def minus(a, b):
    return tuple(x-y for x,y in zip(a,b))


def primitive(a):
    d = gcd(*a)
    require(d > 0, "zero homogeneous vector or tangent direction")
    return tuple(x//d for x in a)


def lorentz(a, b):
    return a[3]*b[3] - 7*dot(a[:3],b[:3])


def det(a, b, c):
    return dot(a,cross(b,c))


def tangent(p, q):
    """An oriented primitive lift of q/q_t - p/p_t."""
    return primitive(tuple(p[3]*q[j]-q[3]*p[j] for j in range(3)))


def normals(rays):
    a,b,c = rays
    n = (cross(b,c), cross(c,a), cross(a,b))
    vol = dot(n[0], a)
    require(vol != 0,"flat flag cone")
    sign = 1 if vol>0 else -1
    return tuple(primitive(tuple(sign*t for t in u)) for u in n)


def clip(poly, a, b, c):
    """Intersect an ordered closed polygon with a*x+b*y+c >= 0."""
    clipped = []
    if not poly:
        return clipped
    p = poly[-1]
    s = a*p[0]+b*p[1]+c
    for q in poly:
        t = a*q[0]+b*q[1]+c
        if (s<0<t) or (t<0<s):
            alpha = Fraction(s,s-t)
            clipped.append((p[0]+alpha*(q[0]-p[0]),p[1]+alpha*(q[1]-p[1])))
        if t>=0:
            clipped.append(q)
        p,s = q,t
    return clipped


def cube_areas(halfspaces):
    area = [Fraction(0) for _ in range(6)]
    for axis in range(3):
        u,v = (axis+1)%3,(axis+2)%3
        for side in (-1,1):
            poly = [(-1,-1),(1,-1),(1,1),(-1,1)]
            for n in halfspaces:
                poly = clip(poly,n[u],n[v],side*n[axis])
            if len(poly)>=3:
                area[2*axis+(side==1)] = Fraction(sum(
                    x*s-y*r for (x,y),(r,s) in zip(poly,poly[1:]+poly[:1])),2)
    require(min(area)>=0 and sum(area)>0,"invalid clipped cone")
    return tuple(area)


def common_face(a, b, na, nb, signs):
    """Returns iff the cone intersection is exactly the cone on common rays.

    The shortcut gives a separating face. Otherwise enumerate *every* extreme
    ray of the intersection of the six halfspaces by its two tight planes.
    The cones are full-dimensional simplicial, the intersection is pointed.
    """
    shared = set(a).intersection(b)
    for r,s,normals_s in ((a,b,na),(b,a,nb)):
        for n in normals_s:
            if all(signs[n,v]<=0 for v in s) and all(v in shared or signs[n,v]<0 for v in s):
                return
    require(len(shared)<3,"coincident cone interiors from different lifted flags")
    all_normals = na+nb
    # Rows within the same cone have known intersection rays. Testing the
    # nine cross-cone plane pairs in addition accounts for all extreme rays.
    for v, other in [(v,nb) for v in a]+[(v,na) for v in b]:
        if all(signs[n,v]>=0 for n in other):
            require(v in shared,"a cone ray lies in an unintended cone face")
    for n in na:
        for m in nb:
            v = cross(n,m)
            if not any(v):
                continue
            for s in (1,-1):
                u = tuple(s*x for x in v)
                if all(dot(t,u)>=0 for t in all_normals):
                    require(primitive(u) in shared,"unintended extreme ray of a cone intersection")


def fan_audit(rows, rank):
    """Check embedded conical intersection, sphere coverage and face galleries."""
    require(bool(rows),"empty rank residue")
    center = rows[0].corners[rank]
    slots = tuple(j for j in range(4) if j!=rank)
    facets = []
    points = {}
    faces = defaultdict(set)
    adjacency = [r.next for r in rows]
    for i,row in enumerate(rows):
        require(len(row.corners)==4 and row.corners[rank]==center,"inconsistent central rank vertex")
        for p in row.corners:
            require(p[3]>0 and primitive(p)==p and lorentz(p,p)>0,"invalid Klein point")
        rays = tuple(tangent(center,row.corners[j]) for j in slots)
        for j,u in zip(slots,rays):
            key = j,row.corners[j]
            require(points.setdefault(u,key)==key,"hanging edge or ambiguous rank on same ray")
        for n in range(4):
            for sub in combinations(rays,n):
                faces[frozenset(sub)].add(i)
        facets.append(rays)
        for j in slots:
            nxt = row.next[j]
            require(0<=nxt<len(rows) and nxt!=i and rows[nxt].next[j]==i,"bad panel involution")
            peer = rows[nxt].corners
            require(all(v==peer[k] for k,v in enumerate(row.corners) if k!=j),"mismatched panel")
            z = [tangent(center,row.corners[k]) for k in slots if k!=j]
            require(det(*z,tangent(center,peer[j]))*det(*z,tangent(center,row.corners[j]))<0,
                    "two incident simplices on the same side of their common panel")
    require(len(set(map(frozenset,facets)))==len(rows),"multiple labels on a geometric open cone")
    ns = [normals(v) for v in facets]
    all_normals = {n for t in ns for n in t}
    signs = {(n,v):dot(n,v) for n in all_normals for v in points}
    for i in range(len(facets)):
        for j in range(i):
            common_face(facets[i],facets[j],ns[i],ns[j],signs)
    # An independent exact coverage test. Pairwise overlaps above have zero
    # area. A missing point on the sphere has an open complement (finite
    # closed cones), and hence misses positive area on one of these six faces.
    areas = tuple(map(sum,zip(*(cube_areas(n) for n in ns))))
    require(areas==(4,)*6,f"incomplete cube coverage {areas}")
    # Connected actual panel galleries for EVERY geometric cone face, including
    # the apex. A panel fixes a subface iff its omitted ray is outside it.
    for face, incident in faces.items():
        start = next(iter(incident))
        seen = {start}
        queue = [start]
        for i in queue:
            for j,v in zip(slots,facets[i]):
                if v in face:
                    continue
                k = adjacency[i][j]
                require(k in incident,"panel walk left its prescribed face")
                if k not in seen:
                    seen.add(k)
                    queue.append(k)
        require(seen==incident,"distinct gallery sheets on the same geometric subface")
    return tuple(sum(len(v)==j for v in faces) for j in range(4))


def unit(p):
    n = lorentz(p,p)
    d = isqrt(n)
    require(d>0 and d*d==n,"non-rational unit site")
    return tuple(Fraction(a,d) for a in p)


@lru_cache(maxsize=1)
def canonical_solids():
    tet = tuple((i,j,k) for i,j,k in product((1,-1),repeat=3) if i*j*k==1)
    trunc = tuple(tuple(2*x+y for x,y in zip(p,q)) for p in tet for q in tet if p!=q)
    octa = tuple(v for v in product(range(-2,3),repeat=3) if dot(v,v)==5)
    return {len(vs): tuple(unit((*p,t)) for p in vs) for t,vs in ((5,tet),(9,trunc),(6,octa))}


def sorted_rank_objects(rows, rank):
    return frozenset(row.corners[rank] for row in rows)


def rank_incidence(rows, source, target):
    data = defaultdict(set)
    for row in rows:
        data[row.corners[source]].add(row.corners[target])
    return data


def barycenter(points):
    v = tuple(map(sum,zip(*(unit(p) for p in points))))
    from math import lcm
    d = lcm(*(x.denominator for x in v))
    return primitive(tuple(int(d*x) for x in v))


def canonical_shape(vertices, edges):
    """Four independent anchor sites determine every unit Lorentz vector.

    Equality of all four scalar products with the anchors gives a complete
    model congruence, including all vertices rather than a chord histogram.
    """
    canon = canonical_solids().get(len(vertices))
    require(canon is not None,"unrecognized number of coarse-cell sites")
    a = min(vertices)
    sites = {x:unit(x) for x in vertices}
    bs = sorted(next(iter(e-{a})) for e in edges if a in e)
    require(len(bs)==3,"coarse cell is not simple at the anchor")
    anchors = [sites[p] for p in (a,*bs)]
    require(det(*(tangent(a,p) for p in bs))!=0,"singular coarse-cell frame")
    ca = canon[0]
    ns = [p for p in canon if lorentz(p,ca)==8]
    key = lambda x,t: tuple(lorentz(x,y) for y in t)
    gram = tuple(key(x,anchors) for x in anchors)
    for neighbors in permutations(ns):
        frame = (ca,*neighbors)
        if tuple(key(x,frame) for x in frame)!=gram:
            continue
        if {key(x,anchors) for x in sites.values()} == {key(x,frame) for x in canon}:
            return
    raise ValueError("no ambient Lorentz congruence with the claimed uniform model")


def convex_facets(vertices):
    """Recover *all* exposed facet vertex sets by exact rational support."""
    facets = set()
    vs = sorted(vertices)
    for p,q,r in combinations(vs,3):
        normal = cross(tangent(p,q),tangent(p,r))
        if not any(normal):
            continue
        side = tuple(dot(normal,tuple(p[3]*x[i]-x[3]*p[i] for i in range(3))) for x in vs)
        if min(side)<0<max(side):
            continue
        facets.add(frozenset(x for x,d in zip(vs,side) if d==0))
    return facets


def owner_solid(rows):
    vs = sorted_rank_objects(rows,0)
    sites_by_edge = rank_incidence(rows,1,0)
    sites_by_face = rank_incidence(rows,2,0)
    edges = set(map(frozenset,sites_by_edge.values()))
    polys = set(map(frozenset,sites_by_face.values()))
    require(len(edges)==len(sites_by_edge) and all(len(e)==2 for e in edges),"multiple or invalid owner edges")
    require(len(polys)==len(sites_by_face),"duplicate owner polygon")
    canonical_shape(vs,edges)
    require(convex_facets(vs)==polys,"polygon panels disagree with exposed owner facets")
    in_facets = Counter(frozenset(e) for poly in polys for e in combinations(poly,2))
    require({e for e,n in in_facets.items() if n==2}==edges,"owner edges differ from polytope edges")
    require(all(center==barycenter(e) for center,e in sites_by_edge.items()),"wrong edge midpoint")
    require(all(center==barycenter(p) for center,p in sites_by_face.items()),"wrong regular polygon center")
    require(rows[0].corners[3]==barycenter(vs),"wrong polytope circumcenter")
    # Each rank-ordered barycentric flag occurs exactly once and is precisely
    # a site<edge<polygon<cell flag of this concrete convex polyhedron.
    flags = {(v,m,f) for f,p in sites_by_face.items() for m,e in sites_by_edge.items() if e<=p for v in e}
    actual = [row.corners[:3] for row in rows]
    require(len(actual)==len(flags) and set(actual)==flags,"coarse cell flag multiplicity mismatch")
    return len(vs)



def matvec(m,p):
    return primitive(tuple(dot(r,p) for r in m))


def matprod(a,b):
    cols = tuple(zip(*b))
    rows = tuple(tuple(dot(r,c) for c in cols) for r in a)
    d = gcd(*(v for r in rows for v in r))
    require(d>0 and rows[3][3]>0,"invalid projective matrix product")
    return tuple(tuple(v//d for v in r) for r in rows)


I4 = tuple(tuple(int(i==j) for j in range(4)) for i in range(4))


@lru_cache(maxsize=None)
def inverse_frame(m):
    cols = list(zip(*m))
    smooth = lorentz(cols[3],cols[3])
    require(smooth>0 and m[3][3]>0,"matrix fails future similitude")
    w = (-7,-7,-7,1)
    for i in range(4):
        for j in range(i+1):
            require(lorentz(cols[i],cols[j])==(smooth*w[i] if i==j else 0),"non-Lorentz frame")
    b = tuple(tuple(7*m[j][i]*w[j]//w[i] for j in range(4)) for i in range(4))
    d = gcd(*(v for r in b for v in r))
    b = tuple(tuple(v//d for v in r) for r in b)
    require(matprod(m,b)==matprod(b,m)==I4,"invalid inverse frame")
    return b


def check_lift(component, corners, nexts, shifts):
    """Verify BFS output as a closed and reached certificate in actual frames."""
    rows,rank = component.rows,component.omitted
    require(rows[0].state==component.root and rows[0].frame==I4,"incorrect frame root")
    keys = {(r.state,r.frame) for r in rows}
    require(len(rows)==len(keys),"two labels for the same state and frame")
    seen, queue = {0},[0]
    for i in queue:
        row = rows[i]
        inverse_frame(row.frame)
        require(row.corners==tuple(matvec(row.frame,p) for p in corners[row.state]),"incorrect ranked corners")
        for j in range(4):
            if j==rank:
                continue
            k = row.next[j]
            require(0<=k<len(rows),"out-of-window rank target")
            peer = rows[k]
            require(peer.state==nexts[row.state][j] and peer.frame==matprod(row.frame,shifts[row.state][j]),
                    "transition not the prescribed register shift")
            if k not in seen:
                seen.add(k)
                queue.append(k)
    require(len(seen)==len(rows),"unreachable extra residue sheets")


def owner_signature(rows):
    vs = sorted_rank_objects(rows,0)
    edges = frozenset((e,frozenset(v)) for e,v in rank_incidence(rows,1,0).items())
    polys = frozenset((f,frozenset(v)) for f,v in rank_incidence(rows,2,0).items())
    return vs,edges,polys,rows[0].corners[3]


def move_owner(m,owner):
    vs,edges,polys,c = owner
    points = set(vs) | {t for t,_ in edges} | {t for t,_ in polys} | {c}
    tr = {p:matvec(m,p) for p in points}
    def parts(objs):
        return frozenset((tr[t],frozenset(tr[v] for v in poly)) for t,poly in objs)
    return frozenset(tr[v] for v in vs),parts(edges),parts(polys),tr[c]


def prototypes(components):
    """Recover a canonical whole owner in every state, without choosing markings."""
    owners = {}
    for c in components:
        owner_solid(c.rows)
        actual = owner_signature(c.rows)
        for row in c.rows:
            if row.state not in owners:
                owners[row.state] = move_owner(inverse_frame(row.frame),actual)
            require(move_owner(row.frame,owners[row.state])==actual,
                    "two flags carrying the same state induce incompatible entire owners")
    return owners


def marked_owners(rows,proto):
    """Check each label's full incoming owner, retaining the edge and polygon."""
    owners = {}
    for row in rows:
        v,e,f,c = row.corners
        actual = move_owner(row.frame,proto[row.state])
        require(actual[3]==c,"owner lost its circumcenter")
        require(owners.setdefault(c,actual)==actual,"coincident centers have different solid projections")
        edge,poly = dict(actual[1])[e],dict(actual[2])[f]
        require(v in edge and edge<=poly,"flag projects to the wrong nested chain of true faces")
    return owners


def coarse_face_star(rows,owners):
    require(len(owners)==2,"a regular face has other than two owners")
    f = rows[0].corners[2]
    (a,b),(c,d) = [(owner,dict(owner[2])[f]) for owner in owners.values()]
    require(b==d and a[0].intersection(c[0])==b,"two face owners disagree on the common polygon")
    require(len(b) in (3,4,6),"non-model polygon")
    root,q,s = sorted(b)[:3]
    n = cross(tangent(root,q),tangent(root,s))
    require(any(n),"collinear face sites")
    side = lambda p: dot(n,tuple(root[3]*p[i]-p[3]*root[i] for i in range(3)))
    require(side(a[3])*side(c[3])<0,"two owner circumcenters sit on same side of face")
    require(all(side(p)*side(a[3])>0 for p in a[0]-b) and
            all(side(p)*side(c[3])>0 for p in c[0]-b),"face is not strictly supporting")
    predicted = {(v,e,f,owner[3]) for owner in (a,c) for e,sites in owner[1] if sites<=b for v in sites}
    require(len(rows)==4*len(b) and predicted=={r.corners for r in rows},"wrong face-star flags")
    return len(b)


def coarse_edge_star(rows,owners):
    e = rows[0].corners[1]
    vs = sorted_rank_objects(rows,0)
    require(len(vs)==2 and e==barycenter(vs),"wrong full edge or midpoint")
    predicted = set()
    panels = defaultdict(set)
    for c,owner in owners.items():
        require(dict(owner[1])[e]==vs,"inconsistent edge endpoints across coarse owners")
        fs = [(f,b) for f,b in owner[2] if vs<=b]
        require(len(fs)==2,"edge in more or fewer than two polygons of its solid")
        for f,poly in fs:
            panels[f,poly].add(c)
            predicted.update((v,e,f,c) for v in vs)
    require(len(panels)==len(owners) and all(len(v)==2 for v in panels.values()),
            "broken boundary cycle in the coarse edge figure")
    require(len(rows)==len(predicted)==4*len(owners) and predicted=={r.corners for r in rows},
            "edge residue misses or duplicates actual incident flags")
    return len(owners)


def root_star(rows,owners):
    root = rows[0].corners[0]
    require(root==(0,0,0,1),"root representative must be in its native origin frame")
    require(Counter(len(vs) for vs,_,_,_ in owners.values())=={4:8,12:24,24:24},
            "wrong actual root inventory")
    cell_data = []
    edge_sites, polygons, expected = {},{},set()
    for c,(vs,eds,fs,_) in owners.items():
        require(root in vs,"owner does not contain the seed as an actual model corner")
        near = [next(iter(u-{root})) for _,u in eds if root in u]
        require(len(near)==3,"invalid corner valency of placed model")
        rays=[]
        for p in near:
            require(all(24*x%p[3]==0 for x in p[:3]),"unregistered root direction")
            u=tuple(24*x//p[3] for x in p[:3])
            require(dot(u,u)==81,"incorrect root edge length")
            rays.append(u)
        n = cross(minus(rays[1],rays[0]),minus(rays[2],rays[0]))
        h = dot(n,rays[0])
        require(h!=0,"origin coplanar with a root-link triangle")
        if h<0:
            n,h=tuple(-x for x in n),-h
        es,ps={},{}
        for m,edge in eds:
            if root in edge:
                require(edge_sites.setdefault(m,edge)==edge,"common edge different as a complete segment")
                es[m]=edge
        for f,poly in fs:
            if root in poly:
                require(polygons.setdefault(f,poly)==poly,"common face disagrees as a complete polygon")
                ps[f]=poly
        expected.update((root,e,f,c) for e,edge in es.items() for f,poly in ps.items() if edge<=poly)
        cell_data.append((vs,set(es.values()),set(ps.values()),n,h))
    require(len(edge_sites)==30 and len(polygons)==84,"the true model root-link skeleton is incomplete")
    require(len(rows)==len(expected)==336 and expected=={r.corners for r in rows},
            "coarse root star and framed flag multiplicities differ")
    contacts = Counter()
    for (a,ae,ap,n,h),(b,be,bp,m,k) in combinations(cell_data,2):
        normal = tuple(k*x-h*y for x,y in zip(n,m))
        common = a & b
        # The two entire model hulls lie in opposite closed halfspaces,
        # and the on-plane *vertices* are exactly their shared vertices.
        require(all((dot(normal,p[:3])==0 if p in common else dot(normal,p[:3])>0) for p in a),
                "left model extends beyond the separating common face")
        require(all((dot(normal,p[:3])==0 if p in common else dot(normal,p[:3])<0) for p in b),
                "right model extends beyond the separating common face")
        require(common=={root} or common in ae&be or common in ap&bp,
                "complete cell intersection is not a common vertex, edge, or polygon")
        contacts[len(common)]+=1
    return contacts


def audit(corners,nexts,shifts,idx,metric_owners=None):
    from one_cap_residues import residues
    cs = [residues(corners,nexts,shifts,idx,k) for k in range(4)]
    proto = prototypes(cs[3])
    require(set(proto)==set(range(len(corners))),"missing registered owner prototype")
    if metric_owners is not None:
        for q,owner in proto.items():
            require(metric_owners.setdefault(corners[q],owner)==owner,
                    "one ordered metric flag has different complete solids in the common gauge")
    summary = []
    for k,comps in enumerate(cs):
        states, sizes, features = set(),[],Counter()
        for c in comps:
            check_lift(c,corners,nexts[idx],shifts[idx])
            group = {r.state for r in c.rows}
            require(not states & group,"duplicate state component")
            states.update(group)
            fan_audit(c.rows,k)
            owners=marked_owners(c.rows,proto)
            if k==0:
                features.update(root_star(c.rows,owners))
            elif k==1:
                features[coarse_edge_star(c.rows,owners)]+=1
            elif k==2:
                features[coarse_face_star(c.rows,owners)]+=1
            else:
                require(len(owners)==1,"separate solids at a single owner flag star")
                features[len(next(iter(owners.values()))[0])]+=1
            sizes.append(len(c.rows))
        require(states==set(range(len(corners))),"incomplete base-state component list")
        summary.append((sorted(sizes),dict(sorted(features.items()))))
    return summary


def representative_inputs():
    """One untrusted geometric input per full-group archive record (seven-tag gauge)."""
    from pathlib import Path
    import hashlib
    import lzma
    from register_residue_templates import all_problems, endpoints, exact_gauges
    data=list(all_problems())
    corners,moves=exact_gauges(data)
    raw=lzma.decompress((Path(__file__).resolve().parents[1]/"paper/witnesses.txt.xz").read_bytes())
    require(hashlib.sha256(raw).hexdigest()=="2b045a757e33ba747338136fc6e757aeedee83e9b1544bf6ca5ac7ab47226592",
            "unexpected archive checksum")
    for family,_,ps in data:
        p=ps[0]
        cs=tuple(corners[t] for t in p.tag)
        candidates=[s for c,h,*s in (list(map(int,line.split())) for line in raw.splitlines()) if (c,h)==(family,0)]
        for n,s in enumerate(candidates):
            ns=tuple(zip(endpoints(p,s),p.s1,p.s2,p.s3))
            mats=tuple(tuple(moves[p.tag[q],r,p.tag[z]] for r,z in enumerate(row))
                       for q,row in enumerate(ns))
            yield (family,n),cs,[ns],[mats]


def negative_controls(c,n,m):
    from dataclasses import replace
    from one_cap_residues import residues
    def rejected(f,kind):
        try:
            f()
        except ValueError as err:
            require(kind in str(err),f"expected {kind}, got {err}")
            return
        raise ValueError(f"false acceptance in regression control for {kind}")
    rs=min(residues(c,n,m,0,3),key=lambda z:len(z.rows))
    rows=rs.rows
    doubled=list(rows)+[replace(r,next=tuple(len(rows)+x for x in r.next)) for r in rows]
    rejected(lambda: fan_audit(doubled,3),"multiple labels on a geometric open cone")
    # Two triangles in the plane z=1 intersect in a hexagon. No vertex of
    # either is contained in the other. Vertex-only intersection checks miss this.
    a=((0,2,1),(2,-1,1),(-2,-1,1))
    b=((0,-2,1),(2,1,1),(-2,1,1))
    na,nb=normals(a),normals(b)
    signs={(z,u):dot(z,u) for z in na+nb for u in a+b}
    rejected(lambda: common_face(a,b,na,nb,signs),"unintended extreme ray")
    bad=list(rows)
    corners=list(bad[0].corners)
    corners[1]=corners[2]
    bad[0]=replace(bad[0],corners=tuple(corners))
    rejected(lambda: fan_audit(bad,3),"hanging edge")


if __name__=="__main__":
    import argparse
    import json
    from one_cap_frames import frames
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full-group",action="store_true",help="audit every full-group archive representative in the seven-tag gauge")
    parser.add_argument("--negative-controls",action="store_true",help="first test duplicate sheets, hidden transverse crossings and invalid rank contacts")
    args=parser.parse_args()
    c,n,m=frames()
    if args.negative_controls:
        negative_controls(c,n,m)
        print("Rejected all three deliberately corrupted local models.",flush=True)
    if args.full_group:
        metric_owners={}
        for idx,cs,ns,ms in representative_inputs():
            print(json.dumps({"full_group_archive":idx,"ranks":audit(cs,ns,ms,0,metric_owners)}),flush=True)
        require(len(metric_owners)==7,"the archive did not realize exactly seven ordered metric flag prototypes")
        print("All seven ordered metric prototypes specify the same entire cell, with identical faces and edges, at every occurrence.")
    else:
        for e in range(len(n)):
            print(json.dumps({"full_group_one_cap":e,"ranks":audit(c,n,m,e)}),flush=True)
