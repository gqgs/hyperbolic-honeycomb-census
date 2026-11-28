# The unrestricted fixed-metric honeycomb census

Lean proves that the specified family has exactly **10,242 full ambient congruence classes** and **10,612 orientation-preserving congruence classes**. The stored theorem has no parameters or hypotheses.

```lean
theorem Census.Geometry.fixed_metric_census :
    Nonempty (Quotient Census.Geometry.ambient ≃ Fin 10242) ∧
    Nonempty (Quotient Census.Geometry.oriented ≃ Fin 10612)
```

Both quotients range over `Census.Geometry.Tiling`. Its elements are locally finite face-to-face covers of the entire curvature −1 Klein ball by isometric copies of the three specified compact solids, with common edge length arcosh(8). At every vertex there are exactly 8 tetrahedra, 24 truncated tetrahedra and 24 truncated octahedra. The full ambient symmetry group is transitive on the vertices. Membership requires no supplied marking or link identification. Proper congruence preserves the orientation of ordered noncoplanar quadruples. Exactly 370 of the full classes split into two proper classes. [Theorem](FixedMetricCensus.lean) · [Geometric definitions](Geometry.lean) · [Orientation computation](archive_geometric_counts.md)

## Proof and certificate boundary

1. The physical recovery theorem recognizes the spherical link and full stabilizer of any eligible tiling, then recovers an original selector and a base flag whose development is congruent to it. Conversely every accepted selector develops over the entire ball with the required incidence and transitivity. A finite comparison of flags detects ambient congruence. [Physical converse](original_geometric_converse.md) · [Development and congruence](universal_development.md)
2. The complete original marked census has 89,868 positions. The one-, adjacent-two- and three-cap trivial-stabilizer tables contribute 28,354, 29,160 and 31,912. The other 32 tables contribute 442. The last nine adjacent-cap upper bounds and the two one-cap upper bounds all have matching original lower bounds. The final one-cap first-row counts are 21,406, 378 and 3,096. [Marked sum](OriginalMarkedCensus.lean) · [One-cap table](P05OriginalCount.lean) · [Adjacent-cap matrix](p14_remaining_fibers.md) · [Three-cap table](p25_sparse_final.md)
3. Every original position has a named geometric assignment. Pairwise separation, realization and the orientation test on the named classes give the two quotient cardinalities. The geometric implication `counts_of_raw_upper` consumes the bound on the original marked sum. The final theorem supplies that bound with `OriginalMarkedCensus.exact_total`. [Geometric implication](ArchiveCensusTwoBounds.lean) · [Assignments](adjacent_one_archive_projections.md) · [Separation](archive_inequivalence.md)

The input generators and SAT solvers propose finite data. The kernel checks the original predicates and certificate deductions used in the theorem. The terminal axiom report is exactly `[propext, Classical.choice, Quot.sound]`. This closure contains no `sorryAx`, custom axioms or compiler-trusted decision procedures. The pinned dependencies are Lean 4.24.0, compiler commit `797c613eb9b6d4ec95db23e3e00af9ac6657f24b`, and mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. [Toolchain](lean-toolchain) · [Mathlib pin](lakefile.lean)

## Terminal replay

Start with the checked component builds from the linked releases. The one-cap table uses the original chart-3 packet, the central symmetry and propagation proof, and the side proof. The numerical joins also use the chart-1 reduction, compatible chart-2 result and positive lower banks. [Chart 3](p05_c3_terminal.md) · [Central seed](p05_mixed.md) · [Side seed](p05_chart1_side.md) · [Source lookups](p05_fast_paths.md) · [Numerical joins](p05_central_bounds.md)

Run from `formal/`. The paths below name component build outputs. Choose these names when building the components or substitute their actual directories. The central, side and chart-3 packages supply `P05MixedExact`, `P05Chart1SideExact` and `P05C3Terminal`. The adjacent-cap output supplies `P14OriginalCount` with the grouped proof pages. The physical and numerical join packages supply `ArchiveCensusTwoBounds`, `P05Chart2Joint` and `P05CentralBounds`. The driver also searches its listed geometry, orientation, three-cap and original positive-bank directories. Supply any separately built transitive packages with additional `--dependency` arguments. [Physical join layout](original_geometric_converse.md) · [Adjacent-cap join layout](p14_remaining_fibers.md)

The first three stages check the numerical reductions. The last three compile the reported terminal declarations. Every stage runs one Lean worker against the pinned component objects.

```bash
set -e
deps=(
  --dependency /tmp/one-cap-mixed --dependency /tmp/p05-fast-release
  --dependency /tmp/p05-side-release --dependency /tmp/p05-c3-terminal
  --dependency /tmp/residual --dependency /tmp/p14-grouped
  --dependency /tmp/previous-physical-join --dependency /tmp/central-physical-join
  --dependency /tmp/central
)
for stage in p05two p05one markedTwo lastOne marked unrestricted; do
  python -B original_census_join.py /tmp/fixed-metric-release --stage "$stage" \
    --lean ../lean-4.24.0-linux/bin/lean --rss-kib 8250000 "${deps[@]}"
done
```

| Terminal declaration | Wall seconds | Peak sampled RSS, KiB |
| --- | ---: | ---: |
| `Census.P05OriginalCount.exact_count` and `first_row` | 11.34 | 2,573,756 |
| `Census.OriginalMarkedCensus.exact_total` | 35.56 | 4,550,168 |
| `Census.Geometry.fixed_metric_census` | 252.84 | 3,836,424 |

Each row reports exactly the three standard axioms above. Reading the final compiled declaration also recovered both quotient types, both numerals and their conjunction directly from the theorem object. The SHA-256 of `FixedMetricCensus.lean` is `5201dc281d73b252dbb241aac7cdd3d61b647b813e0406f777f61698f9ad4c22`. Its proof object in this run has SHA-256 `d381864f805384369d045443baafd516ff0ea63d876a35a1cbcf4064884c45cd`.

A second compilation of the geometric theorem used a new output directory and the same checked prerequisite objects. It took 397.15 seconds with 3,942,948 KiB sampled peak RSS. Byte comparison found identical theorem objects and identical axiom reports. Both terminal compilations occurred after the 35-table numerical proof passed. The optional cold search that *discovers* the chart-3 certificate was paused at a fiber boundary. The archive includes the certificate, its successful independent integer replay and its complete kernel replay. [Chart-3 provenance and receipt](p05_c3_terminal.md)

The private manuscript identifies the catalogued Waterman construction. Human specialist review and historical priority remain open. [Manuscript and review questions](../paper/README.md) · [Contribution declaration](../paper/contributions.md)
