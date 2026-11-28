# Six-mirror cyclic (3,3), ring mask 111000

Candidate from Klitzing's parallelepipedal domain table (unmarked at the
time of our search). No novelty claim.

Let G be the six-by-six symmetric Gram matrix with diagonal 1,
consecutive entries -1/2, opposite entries -3/2, and remaining entries 0.
Its spectrum is {-3/2, 0, 0, 2, 2, 7/2}; hence spacelike normals exist
in Lorentz 4-space. The negative eigenvector is constant, so their sum
is future timelike after choosing orientation. Intersect the six
halfspaces <n_i,x> <= 0. In the affine section sum_i<n_i,x> = -1,
the intersection is bounded since the map x -> (<n_i,x>) is injective,
and all eight vertices have mirror-distance coordinates consisting of
three entries 0 and three entries -1/3. Enumerating triples of independent
active constraints gives their Lorentz norms -2/63 (six) or -4/63 (two).
Thus all vertices are material: the chamber is compact and combinatorially
a cube. Its adjacent dihedral angles are pi/3 or pi/2, so the Coxeter
reflection theorem applies.

For seed x with <n_i,x>=(-1,-1,-1,0,0,0), the exact norm is -2/7.
After normalizing, its three active reflections have common edge
length cosh(ell)=8. The last three mirrors stabilize the seed.

Global construction: let W be the compact chamber's reflection group
and S=W*x the normalized seed orbit. If z lies in the chamber, x
is a nearest point of S: fold any orbit point y toward the chamber
across separating mirrors, decreasing distance to z. Equality occurs
only across a wall through z (or a mirror fixing y). Thus the set of
nearest orbit points at z is precisely the orbit of x under the
stabilizer of z. Voronoi vertices must occur at chamber vertices,
because the stabilizer is constant on each open face and a
full-dimensional dual hull requires a zero-dimensional equidistance
locus. Compactness gives a discrete lattice-invariant orbit. The finitely generated linear reflection group has a torsion-free finite-index subgroup by Selberg's lemma; intersect with the orientation-preserving subgroup to obtain a torsion-free cocompact lattice. The orbit is invariant under this subgroup and has finite quotient. DeBlois, Corollary 6.25, then gives a face-to-face geodesic decomposition by the convex hulls of nearest sites. For a point on a chamber face of codimension k<3, the nearest sites differ only in the span of the k incident normals, hence their hull is at most k-dimensional. Full-dimensional cells therefore occur only at chamber vertices. This
is stronger than merely checking a finite picture for gaps.

Each nondegenerate 3-cell is the orbit of x under a finite chamber
vertex stabilizer, projected to its invariant sphere around z. Those
stabilizers are A3 (chains with labels 3,3) or A1^3 (commuting
reflections). By the ordinary finite spherical Wythoff construction
and equal active mirror distance, their hulls have regular polygon
faces and transitive vertices in H3; the finite subgroups act as
isometries, and all nearest-neighbor edge lengths are ell.
For this mask the full-dimensional hulls are tetrahedra,
truncated tetrahedra and truncated octahedra. The other hulls are
lower-dimensional. Our numerical tests independently check face
lengths, angles and cell incidence, but the exact Wythoff argument
is what supplies regularity. W acts transitively on S by definition.

The entire link at a seed has 30 vertices, 84 edges, 56 triangles:
8 tetrahedral cells, 24 truncated tetrahedra, 24 truncated octahedra.
The link numerically has area 4 pi, zero angle defect at all vertices,
and opposite third-vertex sides across each edge. These count and
metric checks are regressions, not the proof of global coverage.

Sources:
- https://bendwavy.org/klitzing/dimensions/coxeter.htm (candidate)
- https://arxiv.org/abs/1308.4899 (DeBlois, Delaunay tessellation)
- https://arxiv.org/abs/2601.07552 (Martelli, Coxeter polyhedra)

## Exact certificate

`exact_link.py` computes every incident cell by integer reflections of mirror coordinates and rational pair distances, without numerical hull tolerance. Every pair of adjacent vertices has cosh(distance)=8; every cell has degree three at each vertex. Face cycles have exact regular-polygon tangent products 8/9 (triangle), 7/9 (square), 2/3 (hexagon), affine rank two, and all other cell sites strictly on one side of the face support plane. Every edge occurs in two polygon faces. Each spherical link edge has two incident triangles with opposite determinant signs. Exact counts agree with the previous numerical link checks.

This supplies an existence proof of a uniform honeycomb for the specified compact Coxeter domain, conditional only on standard Coxeter reflection and Delaunay results; independent human review remains appropriate. The exact diagram already appears as an unchecked candidate under Klitzing's Parallelepipedal Domains, so this is not a claim of a new diagram. Whether its realization is previously proved or isomorphic to another listed honeycomb still needs verification. The closely related table with additional non-Petrie label-3 links is a different Gram matrix and cannot be conflated with this case.
