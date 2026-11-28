# The round link at an arbitrary eligible site

The input is a family satisfying `Census.Geometry.Eligible` and one of its actual sites $x$. No endpoint or local catalog entry is supplied. The 56 incident cells index the patches. This count and the split into eight tetrahedra, 24 truncated tetrahedra, and 24 truncated octahedra use the inventory in `Eligible`.

In `Census.Geometry.Recovery.SiteSphere`, `roundSphere` gives one explicit linear normalization of the tangent directions at $x$ onto the standard Cartesian unit sphere. Before normalization, the positive form on affine directions $d,e$ is

```text
7 (d · e) + 49 (x · d)(x · e)/(1 − 7 x · x).
```

For the normalized hyperboloid pairing $P(u,v)$, which is positive with square equal to the stored squared distance cosine, `edge_pair` gives the edge-direction inner product as `(P(x,y) P(x,z) − P(y,z)) / 63` when the two actual edges have distance cosine eight. The proof works directly in the chart at the chosen site, with the same normalization for every incident cell.

`patch_triangle` identifies each radial region with the intersection of the tangent sphere and the nonnegative span of the cell’s three linearly independent unit edge directions. `round_cover` proves that the corresponding closed spherical triangles cover the ordinary unit sphere. `round_disjoint` proves that their relative interiors are pairwise disjoint. The supporting-section identity `exposed` says that the intersection with another patch is the entire section cut from the first patch by a supporting plane through the tangent origin. Applying it in the reverse order gives the statement for the second patch. This rules out partial-edge contacts.

`edge_gram` and `triangle_metric` give the three pairwise corner inner products of an actual triangle. In arbitrary order their exact numerators over 81 are

| Cell | Numerators |
| --- | --- |
| Tetrahedron | 72, 72, 72 |
| Truncated tetrahedron | 54, 54, 72 |
| Truncated octahedron | 54, 54, 63 |

The remaining recognition obligation is to prove that every such metric triangulation realized by an eligible site is isometric to one of the supplied six local configurations and that the resulting flag naming agrees with the archived graph. The new theorems do not compare an arbitrary link to any catalog entry. Subsequent use of the finite subgroup tables and rank-zero choices still requires the corresponding archive completeness arguments.

All six Lean files are hand-written. From `formal/`, after the prerequisites for `GeometricGlobalGraph` and `GeometricMotionOrientation` have been built in the chosen object directory, run

```sh
lake env bash -ec '
  export LEAN_PATH="$PWD/.checked:$LEAN_PATH"
  for m in GeometricSiteTangent GeometricSitePatches GeometricSiteBasis \
           GeometricSiteTriangles GeometricSiteRound GeometricSphericalLink
  do
    lean -M 960 -s 49152 -j 1 --root=. -o ".checked/$m.olean" "$m.lean"
  done
'
```

The integer Gram and cell-type certificates run with `decide +kernel`. The geometric axiom reports contain `propext`, `Classical.choice`, and `Quot.sound`.
