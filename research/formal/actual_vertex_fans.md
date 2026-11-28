# The local fan at an actual round link vertex

Fix any eligible tiling, any site $o$, and a physical edge endpoint $y$ at that site. The argument uses the incidence, coverage and face-to-face hypotheses of `Geometry.Eligible`. It accepts no angular list, local graph identification or proposed marked case as an input.

## Geometry and the degree bound

* `GeometricVertexFanIncidence` uses the actual common exposed face of two material cells to show that a cell whose cone contains an existing vertex ray contains the full physical edge. The endpoint therefore occurs among its three actual metric edge neighbors.
* `GeometricVertexFanSectors` proves coverage by the transverse cones at this vertex and disjointness of the strict cones of distinct cell owners. A small step away from the vertex avoids the finitely many nonincident closed cones. Conversely, two overlapping strict sectors would lift into overlapping open interiors of actual spherical triangles.
* `GeometricVertexFanPlane` identifies each resulting sector with the nonnegative span of its two projected round edge directions. Strict coefficients describe its open sector. Its `projected_native` matches these vectors to the exact rotation calculation, with the same positive scalar 27.
* `GeometricFanDecagon` proves a finite rational planar lemma. The ten cyclic test rays through ((100,0),(81,59),(31,95),(-31,95),(-81,59)) and their negatives have all consecutive tangent slopes strictly less than (3/4). Every open acute sector of slope at least (3/4) contains a test ray strictly inside. `grid_next` and `grid_hits` check the linear inequalities and the planar determinant identity in Lean.
* `GeometricVertexFanChart` constructs one real-linear planar chart at the vertex. Two polynomial Gram identities show each actual edge pair in this common chart has dot product and absolute signed area a common positive multiple of precisely the native wedge coordinates witnessed by `wedge_rotation`. All five rotations have slope at least (3/4).
* `GeometricVertexFanTurn` shows that crossing an actual facet reverses the determinant sign of its ordered directions. The rank-two swap reverses it again. Their composition therefore gives a positively oriented successor whose incoming ray is the previous outgoing ray.
* `GeometricVertexFanMarking` turns this successor into a permutation of the actual positively ordered flags at the material edge. Two such flags with the same owner agree. Strict wedges of distinct marked flags are disjoint.
* `GeometricVertexFanScreen` proves that open wedge membership is precisely the pair of positive signed-area inequalities in the common surjective chart. Its `native_step` provides a positive scale for both the real and imaginary parts of the ordered rotation.
* `GeometricVertexFanDegree.degree_le_nine` aligns the first test ray to a genuine edge of a reference wedge. No wedge can contain that wall ray in its interior, since then it would also contain points just inside the reference wedge. The remaining nine probes include a strict interior witness for each actual sector. Disjointness makes the assignment injective.

These files are hand-written Lean except for the mechanically expanded ten rational sign cases in `grid_next`; all those cases, including the ten test coordinates, are present in the source. The calculation needs no external generator or dataset. The above order is a serial dependency order after `GeometricSiteRational`, `GeometricSiteFanCounts`, and `GeometricFacetThird`.

## The physical successor cycle

`GeometricVertexFanReturn` follows the actual rank-two/rank-three successors, tracking their integer Gaussian factors up to a strictly positive real scale. Returning to the initial marked flag therefore gives a strictly positive real Gaussian product. The finite permutation supplies an actual first positive return, bounded by the geometric degree. The existing kernel enumeration in `Wedge.five_fans` gives the five possible multiplicity vectors.

`GeometricVertexFanOrbit.every_vertex` proves this return visits every material cell incident to the edge, exactly once. Every successor cycle needs at least five sectors by the same finite test. Two disjoint cycles would thus need at least ten distinct sectors, contradicting the nine-ray bound. The theorem quantifies over any of the three actual link vertices of any incident physical cell.

In `GeometricVertexFanAngle`, `round_width` identifies each real width with the argument of the pair consisting of the round projected dot product and the oriented area. `one_turn` proves their unwrapped sum is exactly $2\pi$. The Gaussian return gives an integral multiple of $2\pi$. Every term lies strictly between $0$ and $\pi/2$, and the five multiplicity patterns have length at most eight. These facts leave only one positive turn.

## Partial triangles in the coordinate search

The five sorted side-product keys and the five complete fan capacities are literal Lean definitions. The first two entries of each key are the products of the central radius-three direction with the other two directions. The last entry is the product between those two directions.

| Gaussian class | Sorted key | Rotation factor |
| --- | --- | --- |
| 0 | (8, 8, 8) | 8 + 15i |
| 1 | (6, 8, 6) | 2 + 9i |
| 2 | (6, 7, 6) | 1 + 3i |
| 3 | (6, 6, 8) | 4 + 3i |
| 4 | (6, 6, 7) | 3 + 4i |

`GeometricVertexFanKeys.shape_metric` identifies the factor of each ordered physical wedge by this key. The finite comparison uses the seven native Gram rows and three cell determinant sizes. `placed_key` transports the measurement to any common Cartesian frame preserving dot products.

`GeometricVertexFanPartial.partial_upper` identifies a partial list of distinct material triangles with a submultiset of the actual complete fan. Reversing the order of the two noncentral vertices leaves its label unchanged. The test `permitted` requires **a single capacity** that dominates all five partial counts simultaneously. The kernel proves the Boolean test agrees with that quantified condition. An empty partial list passes.

`GeometricVertexFanPrefix.coordinate_prefix` uses distinctness of the unordered three-point sets in the coordinate frame. Its geometric inputs are actual pointed triangles, a common dot-preserving placement, and the three measured products for each input label. Hence an unsuccessful upper-count test really does rule out a partial list embedded in an eligible site link. The separate exhaustive search and its other transition conditions require their own verification.

The terminal modules use the same three standard Lean axioms as the preceding modules: `propext`, `Classical.choice`, and `Quot.sound`. With the preceding site geometry and public `GeometricFacetThird` built in `.checked`, run from `formal/` with pinned Lean and mathlib:

```sh
lake env bash -ec '
  export LEAN_PATH="$PWD/.checked:$LEAN_PATH"
  for m in GeometricVertexFanIncidence GeometricVertexFanSectors GeometricVertexFanPlane \
           GeometricFanDecagon GeometricVertexFanChart GeometricVertexFanTurn \
           GeometricVertexFanMarking GeometricVertexFanScreen GeometricVertexFanDegree \
           GeometricVertexFanReturn GeometricVertexFanOrbit GeometricVertexFanAngle \
           GeometricVertexFanKeys GeometricVertexFanPartial GeometricVertexFanPrefix
  do
    lean -M 960 -s 49152 -j 1 --root=. -o ".checked/$m.olean" "$m.lean"
  done
'
```

The angle identity imports mathlib's standard `Mathlib.Analysis.SpecialFunctions.Complex.Arg`. The finite orbit and five-pattern proofs through `GeometricVertexFanOrbit` can be built independently of it.

## Adapting named face dictionaries

`GeometricLocalFanDictionary`, `GeometricLocalFanStock`, `GeometricLocalFanGroups`, and `GeometricLocalFanModel` adapt the two numerical pruning rules to `Census.LocalFanTrace.Model`. Their namespace is `Census.Geometry.Recovery.SiteSphere.VertexFan.Trace`.

A `Dictionary d nFaces point` supplies four local, checkable facts. Rows below the bound have distinct unordered sets of coordinate triples. Each row has three distinct point IDs. Its shape code is determined by the wedge at its first vertex. Each of its three wedge labels agrees with the measured Gram key at that vertex. A row is physically occupied if an actual pointed flag has all three of those coordinates, in order, in the chosen common placement.

`Trace.stock` injects any list of distinct occupied rows of one shape into the actual site incidence fiber for that cell kind. It obtains the upper bound of eight or 24 directly from the eligible inventory. `Trace.fan` filters to rows meeting the named vertex, locates that same material edge endpoint in each row, and uses the partial-fan theorem. `raw_counts` identifies each count in this physical list with the original search group's length, including when some supplied row IDs do not meet the tested vertex.

`Trace.model` assembles these two proofs and a separately supplied wall-crossing theorem. It applies to any predicate whose true rows lie below the bound and have the stated actual geometric witnesses. The frame must be injective and preserve dot products. Nothing in the adapter assumes a trace leaf or a catalogued link. To replay, build `LocalFanTrace` first, followed by the four modules above in the displayed order.

`GeometricLocalFanEquality.target_rows_eq` converts a live target of 56 in-range coordinate rows into equality with the entire set of physical unordered triangles in the placed frame. Its owner map is bijective by `target_owner_bijective`: row identity is injective on the owners and both cardinalities are 56. The equality does not need separate injectivity or orthogonality of the coordinate function once the geometric hits and row distinctness are established. This module imports `GeometricLocalFanDictionary`.
