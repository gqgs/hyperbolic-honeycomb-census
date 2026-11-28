# Coverage of the named ambient classes by the checked markings

The witness packet assigns each of the 89,868 previously validated selector positions to an original named record and a target flag. Every one of the 10,242 named positions occurs. The packet uses 98,612 compressed bytes. Its SHA-256 is `fb228e26fc1d017dbf4f9cf5b3f51ab125c33846f0d5f806eb9b4b62b344be5e`.

| Source link | Positive selector positions | Named positions reached |
|---|---:|---:|
| One cap | 28,440 | 3,053 |
| Adjacent two caps | 29,424 | 3,744 |
| Three caps | 32,002 | 3,443 |
| Zero caps | 1 | 1 |
| Alternating four caps | 1 | 1 |
| **Total** | **89,868** | **10,242** |

## Witness and independent checks

A record occupies three little-endian bytes before compression. Its low 14 bits name a zero-based position in `Archive.records`. The remaining bits give the target flag paired with source flag zero. The source order follows the 19 nonempty subgroup tables in the original order. Within the three large tables it follows the index in the kernel-positive bit-column theorem. The other source lists come from the original ordered complete table proofs, with the five full-stabilizer tables ordered by their recorded masks. Their original cardinalities and distinct positive names certify completeness at that choice of ordering.

The generator propagates the image of source flag zero through ranks one, two and three. It verifies the metric flag type and every positive-rank move. It encodes the projected source endpoint function and the pulled-back target endpoint function as integers with nine-bit lanes, one lane for each source flag. Exact equality of these integers supplies the rank-zero identity.

The separate checker interprets the branching definitions of the original large positive columns, the original `RuntimeData` list concatenations, and the literal `RegisterTotals.records` order. It assembles the ordinary endpoint arrays from the indicated disjoint charts. Starting at the recorded pair, it visits the orbit of *pairs* under all three fixed ranks. It checks matching metric type at every reached pair and closure under the actual pair of rank-zero transitions. The 67 reusable positive-rank relations require 30,117,717 rank-zero checks across the entire packet. Replacing the first target by the other genuine target in the same subgroup table fails the rank-zero check.

## Lean scope

`ArchiveCoverage.maps_of_projection` uses an explicit map on flags that commutes with all four moves and preserves metric type. It obtains full rooted language equality, then an ambient isometry between the actual developed coarse families at arbitrary source and target bases. `ArchiveCoverage.Equivalent` quantifies over every successful selector ordering and every accepted presentation with the specified masks. `ArchiveCoverage.Covered` requires a record in the literal archive and the original table for that record. `ArchiveCoverage.in_named_range` puts a covered selector in the range of the chosen archive model family. The range statement allows any choice of original realization and base flag at each named record. `ArchiveCoverage.Small.presentation_range` applies it directly to the original `Presentation.classOf` for all 32 settled tables.

`ArchiveCoverage.Small.all_small` covers every original selector in 32 supplied tables. Their 442 positive positions are counted by `settled_positions`. The 16 opposite-cap tables use the existing impossibility theorem. The nonempty smaller tables use the previous complete selector lists. For the five full-stabilizer tables the positive named masks saturate the prior exact cardinalities. The geometry proof checks each chosen projection and both assemblies without rerunning the original positive search.

`ArchiveCoverage.equivalent_of_lanes` supports larger kernel certificates. A selected target chart specifies its lane at a projected source flag. A selected source chart covering the flag and predicting the same projected lane suffices. The theorem recovers a target chart at every flag from the partition supplied by the actual target assembly. `archive_coverage_maps.py` provides the fixed map, clean-chart and original-register lemmas used by the large-table arithmetic proofs.

The complete 89,868-position result in this package is replayed externally by two implementations. The Lean subset described above covers 442 positions. Additional Lean bit-column proofs for the three large tables are separate artifacts. Exhaustion of all conceivable selectors needs the remaining upper proofs, and geometric completeness still needs the converse from arbitrary eligible tilings to a presentation.

## Rebuild

Run from `formal/` after the established positive and archive packages. The three large original bit-column sources are `TrivialPositiveP05N28354Columns.lean`, `TrivialPositiveP14N29160Columns.lean`, and `TrivialPositiveP25N31912Columns.lean`. Pass one or more `--positive-dir` arguments to use another positive release location. Both external programs require only the Python standard library.

```sh
mkdir -p .archive-cover
python -B archive_coverage.py --output .archive-cover/regenerated.xz
cmp archive_coverage.xz .archive-cover/regenerated.xz
python -B archive_coverage_verify.py
python -B archive_coverage_verify.py --tamper-test
sha256sum -c archive_coverage_inputs.sha256
```

With Lean 4.24.0 and the prior geometry and positive-proof oleans available, rebuild the small-table and shared large-map modules serially. The scripts accept `--dependency`, `--work` and `--resume`.

```sh
python -B archive_coverage_small.py --run
python -B archive_coverage_maps.py --run --resume
(cd .archive-cover && sha256sum -c ../archive_coverage_modules.sha256)
```

All claimed Lean proofs report only `propext`, `Classical.choice`, and `Quot.sound`.
