# Three-cap trivial-subgroup projections

The original three-cap table `p2_5` has 31,912 previously certified positive positions. This package compares those positions with named records in `Archive.records`. It reads the same bit columns as the original positive certificate. It also reads the named masks, rank tables and proposed rooted projections from the existing archive package.

| Named target table | Kernel-checked original positions | Method |
|---|---:|---|
| `p2_0` | 7,742 | Two named masks, one projection |
| `p2_1` | 44 | Three named masks, two projections |
| `p2_2` | 3,600 | Seventeen named masks, three projections |
| `p2_5` | 20,526 | 3,421 named masks, six flag permutations |

## Geometric argument

For the proper targets the certificate checks the fixed ranks and flag types of each projection. At a source flag, the selected target option fixes a rank-zero step. The verifier intersects the original columns with the union of the source option columns that predict the same step. The Boolean test gives an actual selected source option for every covered row. Each accepted assembly therefore has the stipulated projected step.

For `p2_2` this test uses 30 source flags. The certificate gives a path from every flag to one of them using ranks two and three. Rank zero commutes with each of these involutions in both assemblies. Projected agreement at a representative propagates backwards along the path. The uniform theorem is `ArchiveCoverage.equivalent_of_anchor_lanes`.

For the six invertible maps from `p2_5` to itself, `CoveragePermutation.chart_match` checks one source chart for each target option, including every flag of its exact domain. Each 40-record certificate block then checks the selected target option IDs against their actual named bit mask, and checks that the corresponding source options are selected at the specified original column position. The certificate can name a longer or shorter last block. The proof requires a left inverse on source flags and one successful test for each active target option.

An equality of all projected rank-zero moves, together with the three fixed ranks, supplies the geometric equivalence in `ArchiveCoverage`. Its `Equivalent` predicate quantifies over both accepted assemblies and all base flags. For an original positive mask, `Covered` specifies a target in the actual register. `ArchiveCoverage.in_named_range` then gives membership in the ambient-isometry class range of the named developed models for each eligible realization. Existence and validity of the original positive models have separate proofs. The converse from arbitrary input tilings and unrestricted upper bounds concern other parts of the classification.

## Rebuild

Use Lean 4.24.0 with the prior endpoint geometry, positive columns, named archive and static projection objects built as in the [archive coverage package](archive_coverage.md). The originals of `RuntimeData.lean` and `Tables.lean` must be available to the generators in `formal/`. From that directory, run

```sh
python -B coverage_columns_release.py .coverage-columns-clean --p25 --lean ../lean-4.24.0-linux/bin/lean
```

The package runs one compiler worker. Use `--prebuilt DIR` repeatedly when the prerequisite objects live outside the default release directories. An interrupted run can be resumed with `--resume` using the same toolchain and external prerequisite objects. For a cold replay choose a new output directory.

The ordered SHA-256 of the 686 generated and authored Lean source modules is `ff5d7880669583660c80ccb4dfb56be0820601fb9a6edf89dca60ab84116439d`. For each module the digest includes its UTF-8 name, one zero byte and the 32-byte SHA-256 of its source. The inherited projection witness is `archive_coverage.xz`, SHA-256 `fb228e26fc1d017dbf4f9cf5b3f51ab125c33846f0d5f806eb9b4b62b344be5e`. The generators propose certificates. All finite checks use kernel reduction.

## Verified checkpoint

The module `CoverageP25ColumnsCensus` proves the following in `Census.CoverageColumns.P25.Iso`.

- `original j hj` proves `Covered p2_5 (mask (ids p2_5 columns j))` for every `j < 31912`, where `columns` is `TrivialPositiveP25N31912.columns`.
- `listed` gives the same conclusion for any mask in the original 31,912-position positive list.
- `geometric` places every eligible assembly realizing a listed mask in the ambient class range of the named models, for any specification whose names equal the archive and any model satisfying that specification.
- `full` proves that the union of the nine assignment bitsets is `2^31912-1`. `disjoint` proves those bitsets are pairwise disjoint. Multiple geometric equivalences could exist independently of the assignment chosen for this certificate.

The three proper target coverage theorems and their counts are in `Census.CoverageColumns.P25` under the names `liveP20_coverage`, `liveP21_coverage`, `liveP22_coverage` and `liveP20_size`, `liveP21_size`, `liveP22_size`. The final geometric theorems printed exactly `propext`, `Classical.choice` and `Quot.sound`. The largest sampled successful geometric module used 2,486,272 KiB. The joined self-projection geometry used 2,442,396 KiB. Generated sources, compiled objects and logs used 94 MiB in the verification workspace.

The authored Lean files are `CoverageColumns.lean`, `CoverageColumnsGeometry.lean`, `CoverageAnchorGeometry.lean` and `CoveragePermutation.lean`. The two Python generators and the serial release runner are `coverage_columns_proper.py`, `coverage_columns_permutation.py` and `coverage_columns_release.py`. The generated Lean modules and objects can be rebuilt from these sources and the prior archive package.
