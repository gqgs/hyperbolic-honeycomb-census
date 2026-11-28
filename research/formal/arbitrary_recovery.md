# Recovering a register from an arbitrary tiling

The complete converse now recovers a selector from one of the 35 original tables for every eligible tiling. The modules below construct its intrinsic orbit machine and supply the physical gallery connectivity used in that proof. [Terminal theorem and replay](original_geometric_converse.md)

The input to `Census.Geometry.Recovery.Machine.packed_accepted` is an arbitrary `Geometry.Tiling`, a family satisfying `Geometry.Eligible`. Its cells are model copies, the family covers the Klein ball face to face, and it is locally finite on bounded distance-cosine balls. Its sites have the prescribed 8/24/24 incidences, and the full ambient symmetry action is vertex transitive. The proof also takes a `Problem` providing fields outside the endpoint validator.

The recovered states are the full ambient symmetry orbits of actual ordered flags. Their positive count divides 336. `numbering` chooses an equivalence with a finite initial segment of the natural numbers. `rank_conjugacy` proves that each of the four packed moves represents its corresponding intrinsic rank change under this equivalence. The choice of numbering may therefore change the packed integers. All three nonconsecutive pairs commute. The ordered-neighbor metric determines one of the seven geometric types. The two internal reorders have joint rotation order three. The rank-zero/one rotation has least positive order 3, 4, or 6 on the physical flags, determined by their type. Passing to symmetry orbits preserves the asserted returns and may shorten periods. Within each individual cell, ranks zero through two connect all its flags.

At a material site every cell containing the point has it as a metric corner. The 56 incident cells form a graph in which two cells are adjacent when they share the site and two of the first cell’s distinct edge neighbors there. In `GeometricThinContacts`, a checked positive-spanning calculation for the three native models shows that nonadjacent incident cells meet only along a line through the site. A sufficiently small coordinate ball meets only incident cells. Deleting all the finitely many exceptional lines preserves preconnectedness and leaves interior points of every incident cell. This proves connectivity of the 56-node graph. Lifting its paths connects the 336 physical flags at the site by ranks one, two and three. Vertex transitivity then connects all symmetry-orbit states using those three ranks alone. Finally, touching cells share a corner, and the locally finite cell cover of the connected Klein ball has a connected intersection graph. Thus the full physical flag graph is connected under all four ranks (`flags_connected`).

The serialized fields are `n`, `s₁`, `s₂`, `s₃`, `tags`, and `orders`. The endpoint word is `wordAt X 0`. The four fields `signs`, `rootReverses`, `options`, and `rows` are copied from the independent input parameter. The definition of `EndpointRegister.Accepted` checks the fixed rank relations and the endpoint word. The applicable supplied link and subgroup, the alignment of the independent selector and orientation fields with the recovered geometry, and the resulting selector enumeration require separate theorems.

## Comparing arbitrary physical tilings

The origin-based local-finiteness condition is invariant under every ambient metric motion. The proof gives the explicit inequality `coshSq origin y ≤ (4/(1−7 o·o)) * coshSq o y`. Applying it at the inverse image of the origin bounds every transformed window by an original one. The other five eligibility conditions transport through the same ambient motion. The new root is `Geometry.Orientation.eligible_image_any`.

Four marked physical points, the root and its three ordered edge neighbors, uniquely determine a motion even when no equality between the cell images has been supplied. For two arbitrary eligible tilings with a common placed flag face, `SiteSphere.opposite_third` proves that the neighboring cell's metric kind and flag type determine its third edge neighbor across that face. The first two edge directions agree. The supporting functional puts both possible continuation points in the outward halfspace. The exact two-valued third-point formula then selects the same side in both tilings. This uses the actual face-to-face and coverage hypotheses. [Round edge metric](rational_link_recognition.md)

## Replay

From the pinned Lean 4.24.0 environment in `formal`, the endpoint release command builds the repository dependencies. With those object files in `.checked`, the following also rechecks the recovery and connectivity modules directly.

```sh
python check.py --endpoint-only --build-dir .checked
python geometric_cell_graph.py
lake env bash -ec '
  export LEAN_PATH="$PWD/.checked:$LEAN_PATH"
  for m in GeometricMachineRows GeometricMachineNames GeometricMachineTypes \
           GeometricCellGraph GeometricMachineSquares GeometricOrbitMachine \
           GeometricMachinePacking GeometricSiteGallery GeometricSiteConnectivity \
           GeometricConeData GeometricLocalCones GeometricMaterialHull \
           GeometricThinContacts GeometricAvoidLines GeometricGalleryConnectivity \
           GeometricGlobalGraph
  do
    lean -M 960 -s 49152 -j 1 --root=. -o ".checked/$m.olean" "$m.lean"
  done
'
```

The three arrays in `GeometricCellGraph.lean` give descent certificates on the prototype graphs. `geometric_cell_graph.py` recomputes them by breadth-first search with exact integer coordinates. Its output is 24 rows at maximum distance 6, 72 at 11, and 144 at 17. The arrays are independently checked in Lean for descent from every row to the stated anchor. The SHA-256 of the entire `GeometricCellGraph.lean` at this checkpoint is `c4fa1c0b5ce873c4cecf1c5f6ca59d0376c6e7714586a0ba3f97f7e89c22c04e`. All remaining recovery and connectivity modules are hand-written. The cone test obtains its input rows and integer determinants directly from the three model definitions. Its compiled proof needs no external geometric data. The raw period and cone certificates report `propext` and `Quot.sound`. The geometric and packing results report `propext`, `Classical.choice`, and `Quot.sound`.
