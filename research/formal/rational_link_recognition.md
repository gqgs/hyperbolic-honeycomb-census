# Recovering the input for round-link enumeration

The six hand-written modules in this checkpoint start with the actual spherical patches in [actual_spherical_link.md](actual_spherical_link.md). Their namespace is `Census.Geometry.Recovery.SiteSphere`.

## Geometry at an arbitrary eligible site

* `round_edges_count` gives exactly 84 undirected projected edges on the radius-three sphere. The edge is the unordered pair of its endpoint vectors. The equal-length shell projects injectively. Each unordered pair therefore has exactly four physical ordered flags, from the two endpoint orders and the two distinct cells across the facet. The count follows from the 336 actual ordered flags.
* `rational_frame` chooses one of the eight incident tetrahedra. The linear coordinate change is bijective, preserves the ordinary dot product, and sends its three corners to the three permutations of $(1,2,2)$. Every actual site-link vertex is rational in this single chart. The proof propagates rationality along the actual site galleries.
* For a triangle with radius-three vectors $a,b,c$, set $g=a\cdot b$, $h=a\cdot c$, and $k=b\cdot c$. The theorem `third_vertex` recovers $c$ from $a,b,g,h,k$ and the side sign. Its three coefficients, before dividing by $81-g^2$, are $9h-gk$, $9k-gh$, and $\det(a,b,c)$. The last multiplies $a\times b$. The absolute determinants for tetrahedral, truncated-tetrahedral, and truncated-octahedral triangles are 5, 9, and 12 respectively.
* `wedge_rotation` projects the two sides at a triangle corner to its Euclidean tangent plane. Their dot product and unsigned oriented-area magnitude are a common positive multiple of one of the integer pairs $(8,15),(2,9),(1,3),(4,3),(3,4)$. `Wedge.actual_bound` proves the corresponding angle is acute and its squared cosine is at most $16/25$, in the equivalent polynomial form on those two components.

## Finite fan reduction

`Wedge.five_fans` takes an arbitrary word of 1 through 9 of the five rotations. Its only return hypothesis is that the exact integer Gaussian product lies on the positive real ray. It proves that the multiplicities in the order above must be one of

```text
(1,2,2,0,0)  (1,2,0,1,2)  (0,0,4,2,0)  (0,0,2,3,2)  (0,0,0,4,4).
```

The word is arbitrary, and multiplication is proved to depend only on its five counts. The finite implication uses `decide +kernel`. The positive-real test alone suffices in this length range. No face-matching parity filter or winding-number filter is needed in the arithmetic enumeration. `Wedge.at_most_one_tetra` is the resulting bound on the first corner type for such words. `Wedge.aggregate` then derives $A+B+C+D+E=30$, $B=2C+D$, and $C+D+E=6$ from the three stated incidence equations. `Wedge.aggregate_count` verifies the 28 pairs $(C,D)$ with $C+D\le6$.

The geometric edge count, projected wedge measurements, and rational root normalization are unconditional for an eligible site. To apply the fan reduction to every vertex in Lean, it remains to order its incident wedges into a once-around cycle, prove the positive-real product and the length bound for that cycle, and sum the resulting corner types across all vertices. This checkpoint does not establish 30 actual link vertices in Lean. The archived six-class exhaustion additionally needs a verified search or case analysis against the geometric triangles, including its chosen pruning rules. No resulting register or global census conclusion is used here.

## Recheck

After building `GeometricSphericalLink` and its dependencies as in the preceding checkpoint, run from `formal/`

```sh
lake env bash -ec '
  export LEAN_PATH="$PWD/.checked:$LEAN_PATH"
  for m in GeometricSiteEdgeCount GeometricSiteContinuation GeometricRoundEdgeCount \
           GeometricSiteRootFrame GeometricSiteRational GeometricSiteFanCounts
  do
    lean -M 960 -s 49152 -j 1 --root=. -o ".checked/$m.olean" "$m.lean"
  done
'
```

The arithmetic witnesses and proofs of geometric transport are in the Lean source. The input tables of the external completion search are used only for comparison in [fixed_metric_links.md](../fixed_metric_links.md). The displayed axiom reports contain only `propext`, `Classical.choice`, and `Quot.sound`.
