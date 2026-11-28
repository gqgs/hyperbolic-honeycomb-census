# Universal endpoint development

The input is a member of `fullSolutions p` for one of the 35 literal supplied problems. This input retains the subgroup and flag numbering. An `Accepted p e` is the packed endpoint after the selected charts have been assembled and the involution, tag, commutation and polygon conditions have passed.

## Four local charts

`RegisterMarks.universalMark` produces a rooted map from a physical template flag graph to the omitted-rank component at **each** table state. It preserves all ranks other than the omitted rank and the physical flag type. The construction permits identifications of flags in the finite quotient.

- At a vertex, all three moving ranks are fixed table columns. The finite certificate gives a rooted map at every state on the 19 contributing tables. Sixteen opposite-cap problems have empty selectors.
- At an edge midpoint, projecting the unknown endpoint involution to the identity gives a fixed graph. A two-coloring records the end of the edge, and commutation of rank zero with ranks two and three restores the required map for the actual involution.
- At a face center, the two sides form polygon belts. Four physical graphs cover all eleven legal ordered side-type pairs. The proof uses the endpoint polygon order and commutation across the face.
- At a cell center, a spanning tree gives a word to each template flag. For every other edge a two-rank relation supplies a detour of smaller certified depth. Induction checks path compatibility at all 240 template flags. The three templates require 73, 13 and 37 such edges.

`RegisterMarks.flags_of_physical_templates` uses the charts and the seventeen hypotheses `GeometryOf (library t)` to prove global flag development and exact intersection of closed flags for **every** marked solution of an original selector. The proof is independent of the number of solutions in that selector. The proof of `RegisterPhysical.physical` checks all 17 templates. Substitution gives the unconditional `RegisterMarks.flags_of_solution`. All 217 generated physical library and proof files are pinned in the source manifest.

`UniversalSite.transitive` exhibits a based return motion carrying any given rank-zero corner to any other and preserving the entire family of flag tetrahedra. The four fixed paths of positive ranks used to connect table states are checked on all 35 tables.

## Global model cells

For every such endpoint, at every base state, `UniversalSite.solid_development_of_solution` gives a homeomorphism from its flag gluing to the whole Klein ball. `owner_eq_union` identifies each complete component that avoids crossing rank three with an actual placed compact solid. The rank-zero corners coincide with the intrinsic vertices of these solids. Based return motions act transitively on those vertices and preserve the whole model-cell family. The proofs check all 32 normalized transition isometries against the physical faces.

Every bounded hyperbolic ball meets finitely many cells. Every point where distinct cells meet lies on a whole proper face exposed on both. To see that the intersection is a *single* common face, compactness restricts it to finitely many incident flags. If the convex intersection escaped every covering face, repeatedly taking midpoints would give a point outside all of them. The kernel checks both arguments in `UniversalCoarseFaces.lean`.

`UniversalSite.eligible_of_solution` proves **all six fields of `Geometry.Eligible`** for the actual family of coarse cells. It quantifies over the original selector membership and every possible base state. Two coarse owners are equal exactly when their developed rank-three centers are equal. The five vertex charts each biject 336 flag rows with 56 distinct center labels and six sectors per center. Lean checks that these centers comprise eight tetrahedra, 24 truncated tetrahedra and 24 truncated octahedra. Injective development and the geometric corner predicate prove that these lists exhaust the actual cells incident at each vertex.

`EndpointLanguage.realizes_same` proves another direction of the classification argument. If two rooted endpoints, possibly on different supplied tables, give the same flag type after every rank word, then they have identical developed coarse and flag families in the common normalized gauges. The proof follows every word through its actual placements. It permits folded markings and different state counts. The finite criterion `EndpointLanguage.same_iff_matrix` characterizes this infinite word equality by a Boolean relation between states that preserves observations and all four transitions. An explicit fold maps all 336 states of a trivial-stabilizer one-cap selection onto 56 states of a full-stabilizer selection. Every fiber has size six. The kernel checks both original selector memberships and the equality of the actual coarse and flag families (`OneCapCover.same_tiling`). The 336-state witness was found at zero-based row 868 of the sorted raw masks for `p0_5`; regeneration reads only its 21 selected options and the two original tables.

## Converse and scope

From an arbitrary eligible tiling, the full ambient stabilizer acts freely on 336 rooted physical flags, and its order times the number of global flag orbits equals 336. `Geometry.Recovery.Edge.rankZero` recovers the intrinsic change of edge endpoint on the orbit quotient by the metric, including orientation-reversing motions. Identifying all possible local links and subgroup tables from an arbitrary tiling, and certifying the numerical finite minimization and orientation count remain open. The numerical classifications 10,242 and 10,612 do not yet follow in Lean.

For an arbitrary eligible tiling, `Geometry.Recovery.unique_facet_neighbor` proves existence and uniqueness of the adjacent cell across any given codimension-one exposed face. Codimension one means its Euclidean affine span in the Klein chart is a coatom. The common intersection equals the whole face. Swapping the two cell–facet incidences is involutive and respects ambient congruences. Every point of the neighboring cell lies on the far side of every oriented plane supporting that facet. The root and first two ordered neighbors select the unique facet. `Geometry.Recovery.FacetRank.next` recovers the fourth move on an arbitrary eligible tiling, and Lean proves it is involutive and equivariant. Recovering the full subgroup selector from an arbitrary tiling remains open.

## Full ambient equivalence inside the supplied family

`EndpointLanguage.selected_congruence` has both directions. Given any two original selections, possibly on different tables and with independently chosen base states, their actual tilings are ambient-congruent if and only if `compareRoots` returns true. Full ambient congruence includes orientation reversal.

The reached-to-physical flag map is a bijection. Its flags retain the cell, site and ordered triple of metric edge neighbors. All four reached moves agree with the intrinsic physical moves. The three pairwise neighbor distances distinguish the seven metric flag types. It follows that an arbitrary ambient motion preserves observations along every rank word. Conversely, equal observations determine every frame along the gallery, and changing a base flag uses an explicit ambient frame.

The finite reference test explores the product of two flag machines. If their rooted observations differ, a distinguishing word has length at most the product of the state counts. For unrooted comparison it suffices to fix one source state and try the target states. This theorem verifies a pairwise criterion. The published-style numerical table of classes still needs a kernel-checked aggregate quotient computation, and the criterion does not prove that every eligible tiling has one of the input presentations.

The ten full-link-group archive witnesses give ten distinct congruence classes of actual eligible tilings. The theorem `EndpointLanguage.Ten.distinct` is an injection from `Fin 10` into the quotient by full ambient congruence. For each of the 45 pairs, short rank words distinguish one source root from every target root. The certificate uses 122 test words across the pairs, with maximum length 16. It also checks the original selector membership of each of the ten witnesses.

The finite presentation type in `EndpointClassification.lean` indexes an actual supplied table, an original selector position and a flag. The theorem `Presentation.realizedEquiv` gives an unconditional equivalence between its quotient by the Boolean flag comparison and the ambient classes attained by these presentations. The attained set is finite. The proof of `Presentation.onto_iff` identifies the remaining geometric surjectivity obligation with finding a congruent original presentation for every eligible tiling. Once that recovery and the size of the finite quotient have been checked, `census_of_recovery_and_count` yields the full geometric census.

For the converse, every arbitrary eligible tiling now yields an accepted packed rank machine using its actual ambient flag orbits. Its seven flag types, four rank changes, all distant commutations, and the prescribed face periods come from the tiling. The side-choice rows and subgroup identity still have to be recovered from the local star. [Arbitrary tiling recovery](arbitrary_recovery.md)

Regenerate and verify with the pinned dependencies from the formal README.

~~~sh
python -B check.py --endpoint-only
~~~

The endpoint generator manifest pins the output bytes. The kernel checks the graph and geometric assertions themselves. The reported axioms of the combined chart and transitivity theorems are `propext`, `Classical.choice` and `Quot.sound`.
