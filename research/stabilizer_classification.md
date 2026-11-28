# Vertex-transitive honeycombs at the fixed Waterman metric and inventory

There are **10,242 ambient-isometry classes** in the following family. Work in $\mathbb H^3$ of curvature $-1$. Require a locally finite face-to-face geodesic cellulation of all space by the prescribed compact convex uniform tetrahedra, truncated tetrahedra and truncated octahedra, with common edge $\cosh\ell=8$ and respectively 8, 24 and 24 incident cells at each vertex. Require the ambient isometries preserving the cellulation to act transitively on its vertices. Orientation-reversing isometries are allowed in both the symmetry group and the equivalence relation.

Here are the counts by the **full geometric stabilizer of a vertex**. In particular 10,135 of the honeycombs have a simply transitive full symmetry action on vertices.

| Rotated caps | Order 1 | Order 2 | Order 3 | Order 4 | Order 6 | Order 24 | Order 48 | Isometry classes |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| None, Waterman | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 1 |
| One | 3,032 | 15 | 4 | 0 | 2 | 0 | 0 | 3,053 |
| Two sharing one axis | 3,682 | 58 | 0 | 4 | 0 | 0 | 0 | 3,744 |
| Two opposite | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| Three | 3,421 | 17 | 3 | 0 | 2 | 0 | 0 | 3,443 |
| Four alternating | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 1 |
| **Total** | **10,135** | **90** | **7** | **4** | **4** | **1** | **1** | **10,242** |

Vertex transitivity forces the same metric link at every vertex. The [local classification](fixed_metric_links.md) exhausts six such links. The previous [continuation and whole-face argument](global_extension_counts.md) gives the two forced extensions and excludes a homogeneous opposite-cap link even without periodicity. The present enumeration covers all vertex stabilizers of the three remaining links. Arbitrary non-vertex-transitive tilings with one of those three links, mixed-link tilings, other inventories and other edge lengths lie outside the count. The precise Waterman identification and the earlier bounded catalogue comparisons stand. Historical priority across the enumeration has not been determined. [Waterman entry](https://bendwavy.org/klitzing/incmats/2nTut+nToe+2nTet.htm) · [Chamber identification](waterman_link.md)

The [independent adversarial audit](census_adversarial_audit.md) reconstructs the six links, proves global coverage directly from the solid flags, and compares every representative with a separate SAT enumeration. It also determines which classes split under orientation-preserving equivalence.

## Marking a transitive action

Fix one coordinate link, its full group $K\le O(3)$, and a subgroup $H\le K$. An initially marked presentation specifies a transitive action with stabilizer $H$ in this chosen frame. There are 336 ordered flags $(u,v,w)$ at a vertex. They select the outgoing edge, its polygon and an incident solid. Each ordered flag is a basis and has trivial stabilizer in $K$. The global flag orbits for the marked action are therefore the $336/|H|$ local $H$-orbits. The involutions $s_1,s_2,s_3$ changing the edge in a polygon, polygon in a solid, or solid at a polygon are already fixed on them. The unknown involution $s_0$ changes the endpoint.

The one- and three-cap links have a group of order six with three subgroups of order two and one of order three. The shared-axis link has a group of order four with three subgroups of order two. The [driver](stabilizer_extensions.py) enumerates **every subset** containing the identity and tests closure using the exact permutations of the 30 directions. Including the trivial and full subgroups gives 6, 5 and 6 subgroup problems.

For each physical edge direction, enumerate all colored identifications of its cyclic fan. Prescribing the image of one flag determines a chart on that fan by $s_2,s_3$. The driver verifies the unique orthogonal map $D$ on the ordered source and target triples, and checks the actual directions in every flag of every chart. The respective numbers of physical charts are 990, 764 and 666. Project to $H$-orbits, and adjoin the inverse correspondence on the target edge orbit. Keep functional relations. These are whole-edge options, each affecting either one block of flags or two. Options on a conjugate physical edge in the same $H$-orbit are obtained by transporting the chart by $H$. Every transitive honeycomb supplies a choice on all the blocks. The [physical fan enumerator](link_flag_transport.py) and [edge option generator](extension_pairings.py) make no reflection-group assumption.

The [integer search](stabilizer_search.cpp) chooses disjoint options covering all blocks. For polygon order $p$, a complete choice must satisfy $(s_1s_0)^p(x)=x$ for every flag $x$. In a partial choice follow the known permutation forward from $x$ and backward to $x$ for at most $p$ steps in total. An already determined path must close. For a gap of one, two or three steps, try every compatible completion of that gap. The last step has at most one option for a specified pair of orbit flags: two physical charts with the same source and same target flag up to $H$ differ only by a target-frame element of $H$. The program checks this uniqueness in the input tables. A longer gap can be postponed. Branch on the smallest available set of full alternatives for one edge block or one polygon gap. Different completions of a selected gap cannot extend to the same total permutation, since that permutation fixes its entire walk. The early exit while counting alternatives is used only when a previously established branching choice is already at least as small. At each leaf recheck every polygon period, the endpoint involution, and its commutation with $s_2,s_3$. There is no truncation of search depth, solutions or time. For all 14 nontrivial subgroups the driver also repeats the raw count with the earlier Python block-by-block backtracker, which branches on single whole-edge options and uses a separate partial-period test. Each distinct-permutation count agrees.

## Certifying actual hyperbolic realizations

A permutation alone is insufficient as a geometric certificate. The following finite check and argument pass from a marked solution to the actual global cellulation.

**Solid boundaries.** Enumerate the supporting faces and their cycles on each of the three genuine hyperbolic model solids in exact coordinates. Their boundaries have respectively 24, 72 and 144 ordered flags. For each model flag store its three involutions changing endpoint, edge or polygon inside that solid, and its ordered triple of link scalar products. There are seven ordered metric types across the models. For every candidate, map each model boundary into the proposed flag quotient starting at a matching flag. Follow all three involutions at every reached model flag. Independent paths to the same model flag must give the very same quotient flag, and its metric type must agree. Exhaust all components on the quotient under the three involutions. A different ordered starting flag of the same metric type gives the same test: transitivity of the intrinsic model on vertices and equality of the ordered corner Gram identify the two placements. A corner determines the entire solid as the orbit of its site under the three edge-bisector reflections. Every one of the 89,866 marked solutions passed this check. [Model flag tables](stabilizer_extensions.py) · [Supporting faces and polygon cycles](cell_face_compatibility.py)

**Facet and ridge development.** Use the compact polar Voronoi candidate $P$, center $O$, and the rational Lorentz crossing $A_u=H_u\operatorname{diag}(D_u^{-1},1)$ from the [coverage proof](global_link_realizations.md). Here $H_u$ is the edge bisector reflection, independent of the group denoted by $H$. A physical chart gives a lift of $s_0$ at each edge. Changing the lift with the same target $H$-orbit changes its frame by $H$. Across a selected edge in a selected actual solid $C$, the two developed solid models agree: $D_u$ matches their ordered corner triples, and $H_u$ preserves $C$ by its generating-reflection construction. The selected regular polygon also agrees on both sides. Its two directions at the site determine its plane, and $H_u$ exchanges edge endpoints within that face.

Crossing an edge and crossing back returns to the original site and ordered flag modulo $H$, by $s_0^2=1$. Since an ordered flag fixes the tangent frame, the product of the crossing matrices is in $H$. Similarly, changing the starting frame by $h\in H$ commutes with the placement of the neighbor up to a member of $H$, because both choices give the same target orbit for the transported flag. This gives the reciprocal, well-defined face pairings on cosets. Around an oriented polar ridge the successive centers follow an actual regular $p$-gon in the selected solid. They return on its $p$th side, with no earlier return. The quotient identity $(s_1s_0)^p=1$ then aligns the whole ordered flag up to $H$. The ridge word itself belongs to $H$, and the consecutive dihedral sectors have total angle $2\pi$.

**Corner development.** Fix a polar corner and its genuine model solid $C$. The finite solid-boundary table maps each concrete flag of $C$ into the quotient. Across a facet containing that corner the next site's solid is the same placed $C$, as above. Every site of $C$ is reached by its connected edge graph, and no move in the corner development can introduce any other site. If two paths reach the same site of $C$, use the local edge and polygon involutions to end at the same concrete flag there. The table gives the same quotient flag for both paths. The two frame placements at this site differ by $H$: they send ordered physical bases in the same $H$-orbit to that very flag. The moves changing the incident flag at a site leave its tile placement fixed. Thus the corner cosets correspond bijectively to the 4, 12 or 24 model sites, with consistent corner identifications. This is the finite coset test previously performed by explicit Lorentz words, now checked for every solution via its model flag tables.

The remainder of the [global argument](global_link_realizations.md) applies with $H$ as the vertex stabilizer of the marked action. Facet reciprocity, exact ridge periods, and finite complete corner stars give a locally hyperbolic complex of compact congruent polars. Its complete connected development covers simply connected $\mathbb H^3$ isometrically. Their centers form a transitive orbit. The bisector inequalities give the actual Voronoi tiles, whose cocompact Delaunay dual is face to face. The model hulls already certify regular supporting faces, intrinsic cell vertex transitivity and common edge cosine 8. The driver also replays the explicit Lorentz matrix and corner-site verifier on the first canonical witness in each subgroup run. A direct replay is available for any other witness. It also evaluates the actual Lorentz conjugates $A_{ku}^{-1}kA_u$ to find the full root stabilizer by repeated neighbor-frame continuation. [Lorentz verifier](global_link_gluing.py) · [DeBlois, cocompact Delaunay theorem](https://arxiv.org/abs/1308.4899)

## Recovering the full symmetry group and eliminating duplicate descriptions

Let $\pi$ project the $H$-flag orbits to those of a strict supergroup $L\le K$. The endpoint permutation descends precisely when $\pi s_0$ is constant on every fiber of $\pi$. All the other flag operations already descend. In that case the same chart lifts give a solution on $L$-orbits, and its model-boundary maps are the projections of the old maps. It gives the same embedded honeycomb. To see this, place the same root star and align one flag across each crossed edge. The two constructions give target flags in the same $L$-orbit. Adjust the $L$-frame there to make the ordered physical flags coincide and continue across adjacent stars. The connected graph exhausts both developments. Conversely, if the embedded honeycomb has a larger full vertex stabilizer, its true global flag orbits give exactly such a projection. Retain a marked solution as **essential** when its indicated $H$ is already the full vertex stabilizer.

An independent check computes the actual stabilizer for every solution by continuing possible isometries. Start with all spatial frame changes $k\in K$. Fix one physical flag $f_u$ at each of the 30 directions $u$. At the neighbor compare the least physical representatives of $s_0([f_u]_H)$ and $s_0([k f_u]_H)$. There is at most one frame change $t\in K$ carrying the first ordered flag to the second. If it is missing or is already ruled out at a neighbor, discard $k$. Repeat simultaneously until stable. The least-representative convention chooses a valid lift at each endpoint; another choice multiplies the neighbor change on either side by elements of $H$, which act in the realized marked honeycomb. After $r$ rounds, the surviving changes match along all paths through $r$ layers of neighbors. At stabilization a surviving root isometry can be continued along every path: the two placements already agree on the selected solid, and the matched ordered flag identifies the next entire star. The initial ambient isometry is fixed by its root frame, so continuation cannot produce a path-dependent change to that isometry. Conversely an actual symmetry survives every round. On every marked solution this independently computed stabilizer order equals the largest order obtained by quotient descent.

A change of root frame acts on $(H,s_0)$ by conjugacy in $K$. For essential solutions, equivalence of embedded honeycombs is precisely this conjugacy. Any equivalence may be made root-preserving using vertex transitivity, and restricts there to $K$. Conversely conjugate complete symbols recursively give the same embedded stars after that frame change, as in the placement argument above. With $H$ fixed use its normalizer $N_K(H)$ and take the lexicographically least vector of whole-edge options in each orbit. Distinct conjugate subgroups contribute once. An essential marked symbol is fixed by exactly $H$ inside $K$, since any further fixing rotation would extend to a global root symmetry. Therefore an independent class count is the sum over **all** named subgroups of $|H|$ times the essential count, divided by $|K|$. The driver compares this arithmetic with explicit normalizer canonicalization. Codes emitted with the three case numbers and indices of the first conjugate subgroup are unique representatives.

| Link | Named subgroup order(s) | Marked pairings per subgroup | Essential per subgroup |
|---|---|---|---|
| One cap | $6,3,2,2,2,1$ | $2,24,20,20,20,28354$ | $2,8,15,15,15,18192$ |
| Shared-axis pair | $4,2,2,2,1$ | $4,56,52,152,29160$ | $4,16,12,88,14728$ |
| Three caps | $6,3,2,2,2,1$ | $2,22,22,22,22,31912$ | $2,6,17,17,17,20526$ |

For example the shared-axis pair has 14,728 essential trivial-stabilizer markings. Its four possible root frames give 3,682 isometry classes with trivial stabilizer. Its three order-two subgroups contribute $(16+12+88)/2=58$ further classes; four have the full order-four link group.

## Independent inequivalence audit of the original ten

The previous witnesses used the target flag-orbit labels. The [coordinate audit](two_edge_audit.py) uses the actual set of hyperboloid sites reachable by walks of **exactly two edges**. Each original realization produces 835 distinct rational Lorentz coordinate tuples. Check the entire set for invariance under every spatial link symmetry. Thus an ambient isometry aligning the roots of two examples with the same link cannot remove a difference in their coordinate sets. In the previous canonical order the symmetric differences of the sets have these cardinalities:

| Link | All unordered pairs within the link |
|---|---|
| One cap | 264 |
| Two sharing one axis | 192, 224, 288, 352, 352, 352 |
| Three caps | 312 |

Across different links the metric link histograms already distinguish the examples. The two forced links each contribute one. This is a separate geometric inequivalence test on the same ten input constructions; it uses neither their earlier distinguishing orbit labels nor the descent count.

## Reproduce or inspect an individual honeycomb

Use Python with SymPy, a C++17 compiler, and assertions enabled. From this directory:

~~~sh
c++ -O3 -std=c++17 stabilizer_search.cpp -o /tmp/coxeter-stabilizer-search
python stabilizer_extensions.py /tmp/coxeter-stabilizer-search
python two_edge_audit.py
~~~

To obtain one canonical code for each of the 3,053 one-cap honeycombs, run the driver with the chosen case and select its witness lines:

~~~sh
python stabilizer_extensions.py /tmp/coxeter-stabilizer-search --case 0 --emit | grep '^witness '
~~~

Cases 1 and 2 give the shared-axis and three-cap lists. A code contains the case, subgroup index, and the chosen option number for each sorted block. The driver reconstitutes the involution and independently verifies geometric gluing for a supplied code. For example, this one-cap witness has full vertex stabilizer of order three:

~~~sh
python stabilizer_extensions.py --verify-code 0 1 1 3 17 19 31 41 51 51 61 65
~~~

The SHA-256 values below cover the canonical witness lines including the word `witness`, single ASCII spaces and one LF per line, in emitted order. They are checks on reproducibility; the enumeration and comparisons use exact integers and coordinate equality.

| Case | Canonical lines | SHA-256 |
|---|---:|---|
| 0 | 3,053 | 2a87b8e94867dc0293df30c3109e5f21d1095a6b74341810b1f4b1b55762eadb |
| 1 | 3,744 | 94cceb3889559ef0f29ccaf126adb6075f8e7e9c0a12005584d90f16b5d3a786 |
| 2 | 3,443 | 5ade0efaa4a895d770c394f3e24d4d58b1b6ea2277034b58c67475ddf2c43137 |

The earlier Waterman and four-cap certificates provide the other two representatives. The classification is a computational proof for this fixed metric and inventory. Independent review can focus on the local six-link exhaustion, the solid-boundary-to-coset argument, and the two stabilizer tests. No historical priority follows from the count.
