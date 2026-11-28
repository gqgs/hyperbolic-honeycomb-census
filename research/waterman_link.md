# An obstruction for the alternative link and an identification of the honeycomb

The histogram $(23,1,0,1,5)$ cannot occur in a face-to-face round spherical vertex link with the prescribed cells. Its angle sums and inventory pass; continuation across a single square side forces a contradiction. The same argument also excludes both inventory solutions with two type-B vertices. The [fixed-metric continuation](fixed_metric_links.md) settles the seven-plus-one case and enumerates every remaining link for this inventory.

The realized histogram $(24,0,0,0,6)$ belongs to an already catalogued hyperbolic honeycomb. Klitzing gives a separate entry for it with a Waterman vertex figure. Folding that construction reproduces the six-mirror chamber and seed exactly. The metric obstruction for tetrahedral Wythoff settings remains valid. [Catalogue entry](https://bendwavy.org/klitzing/incmats/2nTut+nToe+2nTet.htm) · [Previous audit](audit.md)

## The proposed spherical link

Call the three link triangles $T=(3,3,3)$, $U=(3,6,6)$ and $V=(4,6,6)$. The labels are face orders of the honeycomb. Its eight tetrahedra, 24 truncated tetrahedra and 24 truncated octahedra give 8, 24 and 24 triangles of these types respectively. At a corner write $(ij;k)$ for the two incident side labels and the opposite label. The counts at a link vertex are as follows. [Exact fan calculation](vertex_first_fans.py)

| Fan | $(33;3)$ | $(36;6)$ | $(46;6)$ | $(66;3)$ | $(66;4)$ | Proposed count |
|---|---:|---:|---:|---:|---:|---:|
| A | 1 | 2 | 2 | 0 | 0 | 23 |
| B | 1 | 2 | 0 | 1 | 2 | 1 |
| C | 0 | 0 | 4 | 2 | 0 | 0 |
| D | 0 | 0 | 2 | 3 | 2 | 1 |
| E | 0 | 0 | 0 | 4 | 4 | 5 |

An E fan forces $\cosh\ell=8$ by the two wedge angles at a hexagon–hexagon edge. Represent link directions on a sphere of radius 3. The scalar products of adjacent endpoints are then 8, 7 and 6 on sides labeled 3, 4 and 6 respectively. All tiles are the convex, short-arc spherical triangles. This fixes the metric before choosing a frame.

### Propagation across a side labeled 4

Every $T$ corner is A or B and has just one $T$, so the eight $T$ triangles are vertex disjoint. On the other side of each $T$ edge there must be a $U$ with its base of label 3. At an A corner the two $U$ base angles flank $T$. The remaining two $V$ angles share the unique side labeled 4. Thus A has a **unique** local extension from its $T$. These conclusions use only the wedge multiplicities and equality of labels across a face.

By an orthogonal change of frame put one $T$ at the three permutations of $(2,2,1)$. The common dot product is 8, so this placement loses no solutions. For its corner $u=(2,2,1)$, the third vertices of the two flanking $U$ tiles are $(0,3,0)$ and $(3,0,0)$. Each is the unique point of the radius-three sphere satisfying the two scalar-product equations on the side opposite $T$. If $u$ has type A, the other endpoint $u'$ of its side labeled 4 must consequently have dot product 6 with both axes and 7 with $u$. This gives $u'=(2,2,-1)$.

If $u'$ also has type A, the two $V$ triangles already known at it force the two $U$ triangles across their sides labeled 6. The other two corners of the next $T$ are $(2,1,-2)$ and $(1,2,-2)$. For instance the $U$ along $[u',(3,0,0)]$ has specified endpoint products 8 and 6, and its third vertex is on the opposite side from $u$. Therefore the two $T$ triangles are reflections across the plane $z=0$. Coordinate permutations and sign changes give all three continuations from any developed tile. This derivation takes place over the full real sphere. Only the initial tile was put on a lattice by choice of frame.

### The cube cut obstruction

Take one graph vertex for each $T$ triangle. Join two when two of their A corners share a side labeled 4. Each of the three corners of a $T$ is a possible connection. Developing a connected component from a single triangle sends every continuation to the sign change just computed. Its image consists of tetrahedral tiles in the eight octants, with the possible connections forming the cube graph. The map is injective within that component: two distinct tiles in an embedded link cannot occupy the same spherical triangle. An edge leaving the component's octant set requires an unused connection at its source.

In the proposed histogram the unique D has one side labeled 4. Its other endpoint must be A, since B and E have no such side and positive side length excludes a loop at D. Exactly two of the 24 possible connections go unused: the B corner and the A corner paired with D. Every nonempty proper subset of cube vertices has at least three outgoing edges. The verifier checks all 254 cuts, with minimum 3. A component therefore occupies all eight octants. But at the A corner paired with D, the foregoing calculation places D at the reflected tetrahedral corner in the neighboring, occupied octant. Every tetrahedral corner is A or B, whereas D contains no $T$. This contradiction proves nonexistence for every cyclic ordering consistent with the proposed histogram.

There is a modest strengthening. In the notation of the table let $a,b,c,d,e$ be the five vertex counts. Counting wedge occurrences gives $a+b=24$, $b=2c+d$ and $c+d+e=6$. At most $b+(2c+d)=2b$ connections can be unused: the $b$ B corners plus at most one A corner for each label-4 side end at a C or D. If $b\le2$, this is fewer than six. Two or more components would each be proper octant subsets in their own frames and require at least three unused connections apiece. Hence all eight tiles belong to one frame.

In that frame the $T$ corners and the forced $U$ apices already give all 30 vertices, the signed permutations of $(2,2,1)$ and $(3,0,0)$. Exactly 84 unordered pairs have one of the allowed dot products: 24 at 8, 12 at 7, and 48 at 6. A triangulated sphere with these 56 tiles uses 84 distinct edges and therefore uses all those pairs. Each endpoint pair specifies its unique short geodesic arc, hence also the complementary triangles. The resulting link has 24 A vertices and six E vertices. This excludes $(22,2,1,0,5)$ and $(22,2,0,2,4)$ as well. Of the original 28 inventory solutions, one is realized, three are excluded here and 24 are undecided by this argument. At $b=3$ a split would have exactly two components and a three-edge boundary in each frame. The only minimum cube cuts isolate a single vertex or its complement, leaving a one-tile and a seven-tile component. This reduces the next development problem to their relative placement.

## Exact identification with the Waterman construction

Klitzing's dedicated honeycomb entry records six edges of valence eight and 24 of valence five at a vertex, with the alternating truncated-tetrahedron/truncated-octahedron eight-cycle and the five-cycle through one tetrahedron. Its incidence matrix gives the same 24 truncated tetrahedra, 24 truncated octahedra and 8 tetrahedra. The linked vertex figure is Waterman number 8 in the primitive cubic lattice centered at a lattice point, also number 4 in the face-centered cubic lattice centered at a deep hole. Its stated radius is $3/\sqrt2$ in face-centered root units. Multiplying by $\sqrt2$ gives the radius-three coordinates above. Exhausting all supporting triples verifies its hull, including containment of every integer point of norm at most 3. [Honeycomb and edge cycles](https://bendwavy.org/klitzing/incmats/2nTut+nToe+2nTet.htm) · [Waterman vertex figure](https://bendwavy.org/klitzing/incmats/do3ox4oq_zh.htm)

For global equivalence, reconstruct the catalogue’s dual polytope and identify a reflection chamber. In the $+++-$ model put $O=(0,0,0,1)$. For each of the 30 radius-three vectors $v$, take the unit outward normal $N_v=(v,\sqrt7)/\sqrt2$. The reflection of $O$ in this plane is $(\sqrt7\,v,8)$, a point at the required distance in the direction of $v$. Its plane is the perpendicular bisector of that edge. The halfspaces containing $O$ give the dual $P^*$. Indeed in the Klein chart they read $p\cdot v\le\sqrt7$, the scaled polar of the Waterman hull. Its ridge angles are exactly those in the catalogue construction: $\langle N_v,N_w\rangle=(v\cdot w-7)/2$, so at side labels $3,4,6$ the interior angles are $2\pi/3,\pi/2,\pi/3$. Compactness also follows from the chamber decomposition below. [Klitzing's exposition of M. Jacquet's construction](https://bendwavy.org/klitzing/dimensions/coxeter.htm)

Choose the seed symmetry sector $p_1\ge p_2\ge |p_3|$. Its mirrors generate all permutations and even sign changes, a group of order 24. The differences of endpoints of sides labeled 3 are of type $(0,1,-1)$ up to signed permutations. Their bisecting mirrors generate exactly this group. The 30 dual facet normals have three spatial orbit representatives in the sector, $(2,2,1),(3,0,0),(2,2,-1)$. To check that each representative maximizes its scalar product over its orbit throughout the sector it suffices to check the three extreme rays $(1,0,0),(1,1,1),(1,1,-1)$. The verifier checks every orbit member on all three rays. Folding $P^*$ therefore gives the chamber $Q$ with the following outward normal numerators. Divide each row by $\sqrt2$.

| Mirror | Spatial part | Time component |
|---:|---|---|
| 0 | $(2,2,1)$ | $\sqrt7$ |
| 1 | $(3,0,0)$ | $\sqrt7$ |
| 2 | $(2,2,-1)$ | $\sqrt7$ |
| 3 | $(0,-1,-1)$ | 0 |
| 4 | $(-1,1,0)$ | 0 |
| 5 | $(0,-1,1)$ | 0 |

In this order $2G$ is circulant with first row $(2,-1,0,-3,0,-1)$. The products of $O$ with the unit normals are $-\sqrt{7/2}$ on the first three and zero on the last three. This is the exact chamber and the normalized seed of mask 111000. Equality of the oriented Grams identifies the spanning normals by a Lorentz isometry, and equality of the seed products fixes its time orientation. The reflections therefore generate conjugate groups with the same seed orbit under that isometry. Using the full 48-element signed permutation group merely cuts this sector again by $p_3=0$; that reflection fixes $O$ and permutes the six mirrors, so the enlarged group has the same seed orbit.

For completeness, $P^*$ is the actual Voronoi cell of $O$. Its decomposition into the 24 seed-stabilizer translates of $Q$ follows from the orbit-maximum check. In each translate $O$ is nearest by chamber folding. Conversely, if $O$ is nearest at $wy$ with $y\in Q$, then $w^{-1}O=kO$ for some $k\in W_y$ by the nearest-site lemma. Thus $wk$ fixes $O$ and $wy=wk y$ lies in a seed-stabilizer translate of $Q$. Translates of this Voronoi polytope and their canonical Delaunay dual give the catalogue’s reflection construction and the audited construction the same cells and face identifications throughout $\mathbb H^3$. This proves isometric equivalence at curvature $-1$. [Global folding and coverage proof](audit.md)

## What the sources establish

Klitzing explicitly lists this object in the compact examples obtained by the vertex-figure-first method. His introduction attributes the discussion to a community effort around Christmas 2025 and the general convex construction to M. Jacquet. The exact chamber calculation above connects that entry to the separate unmarked parallelepiped row. The first discoverer of this particular honeycomb remains unverified. The linked original Discord messages and an independent refereed treatment of the exact configuration were unavailable in this search. Bourke's independent 2002 account documents the lattice-hull method; it provides background on the vertex figure. Searches by cell inventory, both catalogue names, Waterman identifier, and Jacquet's construction did not yield a further independently attributable proof of this honeycomb. [Klitzing's account](https://bendwavy.org/klitzing/dimensions/coxeter.htm) · [Bourke on Waterman polyhedra](https://paulbourke.net/geometry/waterman/)

## Reproduction

From the research directory, run the following with Python assertions enabled. The new verifier uses only the standard library. The earlier fan verifier also requires SymPy.

~~~sh
python vertex_first_fans.py
python waterman_link_certificate.py
~~~

The sphere solver intersects two real planes with the radius-three sphere, verifies the square roots in rational arithmetic and selects the unique solution on the required side of a great circle. The output includes the complete cube cut distribution. Independent checks enumerate the Waterman hull support planes, eligible metric edges, dual facet orbits and all 36 chamber Gram entries.
