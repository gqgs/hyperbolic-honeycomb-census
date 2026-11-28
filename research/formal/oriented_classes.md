# Full ambient and orientation-preserving congruence

For every geometrically eligible tiling, an ambient congruence class contains exactly one or two orientation-preserving congruence classes. The one-class case occurs precisely when some symmetry of the tiling reverses orientation. The two-class case consists of the tiling and its reflected image. Both equivalence relations and the underlying extensional Klein-ball tiling type are the original ones from `Geometry.lean`.

For every original selection from the 35 supplied tables, the proper-class count is **two exactly when its four-rank graph admits an alternating two-coloring constant on states with equal rooted metric languages**. A coloring of a nonminimal marked graph must pass this last condition. `Census.Geometry.Orientation.selected_fiber_card` proves the full equivalence. The exact archive replay gives 370 splitting entries and 9,872 nonsplitting entries. Their 10,242 distinct full ambient classes have 10,612 proper classes above them. [Named geometric counts](archive_geometric_counts.md)

## Proof

1. Normalize each homogeneous Klein coordinate vector by the positive square root of its hyperboloid norm. Distances determine the mixed Lorentz product of every pair of normalized vectors, including its sign. The determinant of the mixed Gram matrix of two arbitrary ordered quadruples determines the product of their signed normalized volumes. Consequently every metric motion multiplies every such volume by the same sign. `GeometricMotionOrientation` and `GeometricOrientationCharacter` prove these statements for the extensional metric isometry type. The positive-volume test agrees with the original coordinate determinant predicate after a fixed row transposition.
2. Take the ordered quadruple comprising a physical site and its three named edge neighbors. At each of the 32 possible rank transitions the product of the two integer homogeneous determinants is strictly negative. Lean also checks that all 128 carried representatives have positive time coordinate. The mixed-volume theorem transports this result to an arbitrary world frame. Surjectivity onto physical flags and identification of the four intrinsic moves give a genuine alternating orientation of the physical gallery for any supplied endpoint.
3. Connectivity of the physical gallery implies that two alternating two-colorings agree everywhere or differ everywhere. Its orientation descends to the actual full ambient orbit graph precisely when every cell-preserving ambient symmetry is proper. Rooted-language equality for two prescribed physical flags is equivalent to a motion matching the flags and the tilings. Quotienting the finite named states by that equality recovers the true orbit graph, preserving every rank and every metric type.
4. Reflection in the first coordinate plane fixes the origin, preserves eligibility and negates the signed volume of every quadruple. Every full ambient copy of a tiling is properly equivalent to the tiling or its mirror. Those two representatives coincide in the proper quotient precisely when the original tiling has an improper symmetry. `fiber_card` gives the actual cardinality of the corresponding fiber of the map from the proper quotient to the full quotient.

All printed geometric theorem roots use only `propext`, `Classical.choice` and `Quot.sound`. To check the source and all its local imports in the pinned Lean 4.24.0 and mathlib environment, run from `formal/`.

~~~sh
python -B check.py --endpoint-only --build-dir .checked
~~~

The endpoint release includes `GeometricOrientedFiber`. To inspect the specific root after the build, export `LEAN_PATH="$PWD/.checked:$LEAN_PATH"` within `lake env` and run `lean GeometricOrientedFiber.lean`. The source of the flag-orbit recovery and the numerical classification of the archive are separate parts of the argument. [Arbitrary geometric recovery](arbitrary_recovery.md) · [Ambient archive separation](archive_inequivalence.md)
