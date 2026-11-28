# Which links determine their global honeycomb?

At $\cosh\ell=8$ the one-cap link has at least two inequivalent vertex-transitive extensions, the two-cap link sharing one axis has at least four, and the three-cap link has at least two. The unrotated Waterman and alternating four-cap links each force a unique extension. The opposite-cap link admits no extension with that link at every vertex, even without symmetry or periodicity. Here equivalence is by any ambient hyperbolic isometry, including orientation reversal.

The hypotheses are a locally finite, face-to-face geodesic cellulation of all of curvature $-1$ hyperbolic three-space by the three prescribed compact convex uniform solids, a common edge length, and the **same given metric link at every vertex**. The local inventory is eight tetrahedra $T$, 24 truncated tetrahedra $U$ and 24 truncated octahedra $V$. Vertex transitivity refers to the isometries preserving the cellulation. The lower bounds count actual isometry classes of honeycombs. The middle column below is exhaustive under the additional hypothesis that every metric symmetry of the vertex link extends to a global symmetry fixing that vertex.

| Caps | Vertex-transitive extensions with full link stabilizer | Result without this stabilizer hypothesis |
|---|---:|---|
| None | 1 | Unique, even without transitivity |
| One | 2 | At least 2 vertex-transitive extensions |
| Two sharing one axis | 4 | At least 4 vertex-transitive extensions |
| Two opposite | 0 | Impossible, even without periodicity |
| Three | 2 | At least 2 vertex-transitive extensions |
| Four alternating | 1 | Unique, even without transitivity |

There are consequently ten pairwise nonisometric examples in the table. The [complete subgroup enumeration](stabilizer_classification.md) subsequently gives exactly 3,053, 3,744 and 3,443 vertex-transitive extensions of the one-cap, shared-axis two-cap and three-cap links respectively. The ten cases counted here provide its full-link-stabilizer part. Mixed links at distinct vertices and different inventories or edge lengths are separate problems. [Classification of the six local links](fixed_metric_links.md) · [Global coverage and cell certificates](global_link_realizations.md)

## Enumerating global extensions from endpoint changes

Fix the coordinates of one of the six links, and let $K$ be its full metric symmetry group. The 336 physical flags $(u,v,w)$ select an edge, one polygon at that edge, and one solid at that polygon. Orbit labels are canonical relative to the chosen link coordinates: number the $K$-orbits by their lexicographically least ordered flag, starting at zero. An arbitrary isometry between two placements of the same link gives exactly this identification of orbit labels, since any two choices differ by an element of $K$.

Consider a vertex-transitive extension whose vertex stabilizer induces all of $K$. Its global flag orbits are exactly these local orbits. Changing the endpoint of an edge therefore induces a single involution $s_0$ on them. The fan about a fixed physical edge is a polygonal cycle of cell and face incidences. One prescribed image of a flag determines transport of the entire fan by the two operations fixing the edge, $s_2$ (change polygon) and $s_3$ (change solid). The [flag code](link_flag_transport.py) tries every target edge and every possible image, and checks all polygon orders and cell types. Any geometric edge correspondence must appear.

The [extension enumerator](extension_pairings.py) selects options for whole edge orbits. It projects every physical chart to a relation on $K$-orbits and adjoins its transpose. A consistent relation must be a function and then is an involution on the two edge orbits involved. Choose one such option for each yet-unassigned block of flags. Polygon traversal changes endpoint and then edge in its polygon; after its prescribed $p=3,4,6$ steps it must return to the original orbit. A partial choice is pruned only after a fully determined $p$-step path fails this test. Each physical edge of a fixed $K$-orbit is represented because $K$ acts at the vertex. Consequently every extension satisfying the stabilizer hypothesis yields one of the enumerated permutations.

Each surviving permutation was run through the rational Lorentz verifier. It checks actual polygonal facet identifications, all 168 oriented ridge periods, every corner development, and the three full cell-site orbits with their prescribed edge lengths. The [coverage proof](global_link_realizations.md) applies separately to each set of matrices. The same ordered Gram triples conjugate each cell-orbit model to the previously verified regular-faced hull. Thus every enumerated candidate gives an actual honeycomb and realizes all of $K$ at its vertex.

### Why the counted extensions are different

Align a chosen vertex of one extension to a vertex of the other. Transitivity allows the latter to be moved to its chosen root. The induced frame change is in $K$, so it acts trivially on the named flag orbits. A differing $s_0$ image is therefore an intrinsic inequivalence witness. Small distinguishing sets of labels are:

| Link | Test orbit(s) | Distinct images in its extensions |
|---|---|---|
| One cap | $7$ | $7$ or $42$ |
| Two sharing one axis | $(20,60)$ | $(25,69)$, $(25,79)$, $(67,28)$, $(77,69)$ |
| Three caps | $6$ | $6$ or $7$ |

Conversely a fixed $s_0$ determines the entire realized extension up to isometry. At a root take a physical edge and one of its flags. The target orbit of that flag fixes the neighbor's full star placement: two possible target flags in that orbit differ by an isometry of the complete model link. The actual selected solid and one of its polygons give the corresponding ordered corner at the new endpoint. That ordered triple of independent tangent vectors fixes the embedding of the neighbor link uniquely. The geometric shapes used here are fixed. At the source a solid with a prescribed ordered corner is already determined by its three edge directions and edge length, as can also be seen from the three generating bisector reflections. The same argument applies at every reached vertex. The connected edge graph then determines the embedded stars and their cells everywhere. This also explains why different generating subgroups or choices of frames cannot multiply the count.

### Two links with forced continuation

For either the Waterman link or the alternating four-cap link, fix any physical direction $u$ and a flag $f$ there. Exhaust **all** compatible physical charts at $u$ before imposing any quotient pairing. The set of target labels $[c(f)]_K$ has size one, for every one of the 30 choices of $u$ in each link. The preceding placement argument now forces each neighboring star without assuming that any link symmetry extends, or that the tiling has any symmetry at all. Induction along edge paths identifies any realization with the known one. Its existence supplies a consistent development. In particular a different choice of chamber or of a vertex-transitive group presenting either of these two honeycombs would describe the same embedded cellulation. [Forced continuation and counts](extension_pairings.py) · [Waterman chamber equivalence](waterman_link.md)

## Opposite caps fail a local face test

The previous integer-weight contradiction counts flags in a finite quotient and excludes cocompact realizations. A separate finite obstruction now removes the quotient assumption. Keeping information about **all corners of one solid at once** is essential to this test. [Whole-cell and face verifier](cell_face_compatibility.py) · [Earlier finite-quotient certificate](opposite_cap_obstruction.py)

1. Take the actual 4-, 12- and 24-site model solids from the exact reflection orbits. Enumerate their supporting facets, edges and polygon boundary cycles from the convex hull. At each of the simple vertices, order its three incident edges so the corner products are $(8,8,8)$, $(8,6,6)$ or $(7,6,6)$ respectively, read on pairs $01,02,12$. An **ordered corner state** is an ordered triangle of the prescribed local link with those products, modulo the full local $K$. This use of $K$ names placements and assumes no global symmetry. In the opposite-cap case there are four possible states per model vertex for each type.
2. Assign a state to every vertex of a fixed model solid. Along each edge choose a face of the solid and compare the corresponding ordered flag at each endpoint. Require that this pair of orbit labels occurs in an allowed physical edge-fan chart. Every real tiling satisfies this necessity for either choice of face. A binary constraint search enumerates all assignments. Its pruning removes a state only when it has no legal partner in the adjacent domain; it branches over every remaining state. Counts use a fixed labeled model solid, so symmetries of that model have not been divided out.
3. Record the cyclic word of local flag-orbit labels along each polygon of each decorated solid. At each corner the order is (outgoing edge, incoming edge, remaining edge). Record both directions and identify cyclic shifts. If the same polygon bounds the neighboring solid, its word is obtained by applying $s_3$ at every corner. Indeed $s_3$ keeps the endpoint, both polygon edges and the polygon and changes just the selected solid. The class of $s_3 f$ depends only on the class of $f$. This word condition is necessary even when the two solids have the same type.
4. In one simultaneous round remove a decorated solid if **any** of its face words has no transformed word in the entire preceding pool. The test permits a different hypothetical neighbor for each face and uses only the presence of a word. These relaxations retain every actual neighborhood. Inductively, every solid of an infinite face-to-face tiling with the prescribed link at each vertex would have survived every round.

| Completed pruning rounds | $T$ assignments | $U$ assignments | $V$ assignments |
|---:|---:|---:|---:|
| 0 | 10 | 96 | 9,282 |
| 1 | 10 | 26 | 66 |
| 2 | 10 | 26 | 10 |
| 3 | 10 | 1 | 10 |
| 4 | 1 | 1 | 0 |
| 5 | 1 | 0 | 0 |
| 6 | 0 | 0 | 0 |

Thus even a nonperiodic all-opposite-cap honeycomb is impossible. Six rounds inspect only finitely many adjacencies. A single opposite-cap vertex in a tiling with other link types is outside the obstruction.

The full computation is repeated with the opposite choice of eligible slot ordering at every model vertex and reversed witness-face traversal. Both give every row above. An independent metric check reflects the preceding polygon corner in the perpendicular bisector of the next edge and recovers the following corner exactly. As positive controls the unrotated Waterman link retains $(1,1,1)$ decorated solids and the alternating four-cap link retains $(2,2,2)$ through stabilization. These counts are fixed-model assignments for the face test, distinct from global isometry counts.

## Why geometric vertex transitivity gives a cocompact action

Let $G$ be the full group of ambient isometries preserving a locally finite cellulation as above and let $o$ be a vertex. Its stabilizer injects into the finite metric link group. An isometry fixing $o$ is determined by its differential there, and the edge directions span the tangent space. Local finiteness isolates $o$ among vertices. Isometries sufficiently close to the identity must therefore fix $o$; within its finite stabilizer the identity is isolated. This proves discreteness. Properness can also be seen directly: if a compact set $C$ meets $gC$, then $go$ lies in a bounded ball about $o$. There are finitely many such orbit vertices and only $|G_o|$ elements per orbit point.

The closed star of $o$ is compact, being a union of 56 compact solids. If $G$ is vertex-transitive, every cell contains the image of $o$ under some $g$, and so is contained in $g\,\mathrm{Star}(o)$. The quotient of all of $\mathbb H^3$ by $G$ is the continuous image of that compact star. This proves cocompactness of the **full** symmetry action. If transitivity was originally witnessed by a subgroup, the full group contains it and is transitive too. An analogous finite union of stars suffices for finitely many vertex orbits.

For finite generation, choose for each neighbor $v$ of $o$ an element $t_v$ carrying $o$ to $v$. These 30 elements generate a subgroup transitive on vertices: if $h o=x$, then all neighbors of $x$ are $ht_v o$. The edge graph is connected. Adjoining the finite $G_o$ now generates $G$. In the hyperboloid model $G$ is linear in dimension four. Selberg's lemma gives a finite-index torsion-free subgroup; intersecting with orientation-preserving isometries preserves finite index. This subgroup still acts cocompactly, yielding the finite cell and flag counts used in the previous argument. The whole-face obstruction above does not need this reduction.

## Catalogue and literature comparison

The unique unrotated extension is the catalogued $2N\ \mathrm{tut}+N\ \mathrm{toe}+2N\ \mathrm{tet}$ honeycomb with the specified Waterman figure. Klitzing's entry has six valence-eight and 24 valence-five edges at each vertex. The unique four-cap example has 18 valence-six and 12 valence-five edges. The three other realized histograms differ from both. Within any one of those three histograms the same metric link, cell inventory and incident edge valences recur; the endpoint witnesses above distinguish their global extensions. The earlier non-simplicial chamber comparisons and the bounded tetrahedral Wythoff exclusions remain applicable. [Klitzing’s incidence entry](https://bendwavy.org/klitzing/incmats/2nTut+nToe+2nTet.htm) · [Non-simplicial comparison](global_link_realizations.md) · [Tetrahedral exclusion](audit.md)

The use of colored flag involutions follows the Delaney–Dress approach to equivariant tilings. Zeller, Delgado Friedrichs and Huson use this language for a systematic enumeration of two-dimensional periodic tilings. The present certificates separately develop fixed three-dimensional hyperbolic solids, prove coverage for each positive example, and compare ambient isometry classes. These sources provide methodological context. Historical priority for the additional extensions and identification against all possible non-simplicial catalogue presentations remain unverified. [Dress, 1987](https://doi.org/10.1016/0001-8708%2887%2990053-3) · [Zeller, Delgado Friedrichs and Huson](https://arxiv.org/abs/2007.10625)

## Reproduction

From the research directory, with Python assertions enabled and SymPy installed:

~~~sh
python extension_pairings.py
python cell_face_compatibility.py
python opposite_cap_obstruction.py
~~~

The [fixed-family census](stabilizer_classification.md) resolves the proper-stabilizer count and gives an independent two-edge coordinate audit of these ten extensions.
