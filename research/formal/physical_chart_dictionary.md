# Physical edge charts and the original option dictionaries

At a marked site, the flags pointing along one material edge form exactly one component under the two moves that preserve the first direction. The first move swaps the trailing two directions within the cell. The second goes to the other cell on the chosen face. The signed gallery visits every positively oriented flag at the edge, and the swap reaches its oppositely oriented partner. This gives `PhysicalChart.fiber_reachable` and `sameHead_iff_reachable`. None of the arguments restricts the chart to orientation-preserving maps.

`PhysicalChart.Raw.encode` associates a unique target seed to every actual whole-fan chart and recovers its action on each flag. The fixed source seed is the first of the 336 rows with the given first corner. `Raw.encode_pairs` recovers the entire relation on the actual flag-orbit states, including its inverse pairs. Its hypotheses are a valid original mark, a genuine edge chart and a source flag in its fiber. The archive recognition and vertex-transitivity results provide these hypotheses for a physical tiling. All Lean names in this note start with `Census.Geometry.Recovery`.

On each of the six original links, a rank word takes the chosen source seed to every row with its first corner. Record nineteen successive positions starting at the seed and alternating the two fan moves. A hexadecimal digit records the seven-valued flag tag, with 8 added when the flag is the seed. The return indicator distinguishes shorter periods with repeated tags. A whole-fan chart preserves the signature by injectivity and rank and tag preservation. The finite checker verifies that signature equality with the source seed is equivalent to membership in the archived geometric seed mask. The resulting numbers of directed charts are 990, 764, 666, 792, 1,440 and 720. `physical_chart_tables.py` reconstructs those masks from the rigid-coordinate charts in `audit_geometry.py` and compares every reconstructed image on every row.

For the ordinary links, the projection sends each ordered flag pair and its inverse to the relevant original subgroup quotient. `PhysicalChart.Options.Collision` exhibits one named source with two distinct targets. `PhysicalChart.Options.Represents` gives a bounded original option ID and proves, for every pair of natural-number lane indices, membership in the whole projected relation exactly when that option is active and points to the second index. A positive test reads the original option's entire domain mask and checks its packed value on every projected pair. A negative test identifies two concrete projected pairs witnessing the collision. The finite coverage of source rows is proved separately from the option tests.

| Original link | Directed seeds | Subgroup tables | Collision witnesses | Matching option incidences |
| --- | ---: | ---: | ---: | ---: |
| One cap | 990 | 6 | 1,320 | 4,620 |
| Adjacent two caps | 764 | 5 | 714 | 3,106 |
| Three caps | 666 | 6 | 888 | 3,108 |
| Opposite caps | 792 | 16 | 1,728 | 10,944 |

The kernel checked all 33 tables. `PhysicalChart.Options.chart_option` in `GeometricPhysicalChartDictionaries` gives the stated alternative for every allowed seed. This root and `Raw.encode_pairs` both report only `propext`, `Classical.choice` and `Quot.sound`.

The input to each quotient test is the literal `quotientData c j` and the original `Problem` in the repository. There are 26,428 chart/table combinations. The geometric enumeration and a separate colored-graph walk calculation recover the same chart maps on all six links. [Independent audit](local_link_forced.md)

## Reproduction

Use the pinned Lean 4.24.0 project. From `formal/`, generate the original flags and quotient rows following the [quotient replay](local_quotient.md). The following source-only build rechecks the imports and runs each Lean process serially. The generated chart and quotient directories contain the named Lean sources.

```sh
python -B physical_chart_tables.py /tmp/coxeter-charts
python -B physical_chart_options.py /tmp/coxeter-charts --quotient-data /tmp/coxeter-quotient
lake env python -B gallery_checkpoint.py --generated /tmp/coxeter-link \
  --generated /tmp/coxeter-quotient --generated /tmp/coxeter-charts \
  --build-dir /tmp/coxeter-chart-proof GeometricPhysicalChartOriginal GeometricPhysicalChartDictionaries
```

Running either of the first two commands again with `--check` checks every generated source byte. The bounded runner `physical_chart_check.py` can instead reuse explicit prebuilt directories. It records SHA-256 for the compiler, the Lean sources, their directly imported objects and each output. With the dependencies already compiled, use `--resume` to skip previously checked proofs. After generating all inputs, `--frozen --part FIRST STOP` assigns a half-open interval of table numbers to one worker. With a common checked output directory, `--join-only` then joins the completed table theorems. Indices 0–5, 6–10, 11–16 and 17–32 correspond to the four rows of the table above.

A read-only audit using `--quotient-data PATH --audit-only` re-emitted the proposed sources in memory and verified 289 source/object receipts, the pinned compiler, 567 directly imported object references and the associated kernel logs. It compiled no modules. The SHA-256 over the sorted source manifest is `e5b9789f692d6edc21ca1aba21f4ad087053ef2e46ad4536957fff859936a350`. The terminal source itself hashes to `3216209af137e7df9e00bd8e3a827571ecdeeb4f5caa468e0faef03caffcbbf4`.

The numerical proofs use ordinary kernel reduction. Python supplies finite data, candidate option indices and collision witnesses. The kernel proves the logical alternatives against the checked Lean graph, the original table lanes and the declared site marking. The conclusion concerns rank-zero chart coverage. The [geometric converse](original_geometric_converse.md) uses this chart theorem to recover a globally congruent original selector.
