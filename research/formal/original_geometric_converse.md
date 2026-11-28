# Recovering an original selector from a physical honeycomb

Fix curvature −1 and the three compact Klein-model solids in `Geometry.lean`, with common edge length arcosh(8). A `Geometry.Tiling` covers the entire ball face to face, is locally finite, has 8 tetrahedra, 24 truncated tetrahedra and 24 truncated octahedra incident at each vertex, and has an ambient symmetry carrying any vertex to any other. These eligibility conditions are the entire geometric input.

`Census.Geometry.Recovery.SelectorRecovery.physical_to_original` asserts that for every such tiling there exists an entry of an actual original `fullSolutions` list and a base flag whose development is ambient-congruent to the input. Full ambient congruence includes orientation-reversing motions. The converse direction, eligibility of every original presentation at every base, is `Presentation.global`. Together with the finite congruence test, `original_classes` gives an equivalence between all full ambient classes of eligible tilings and original presentations modulo the checked finite rank-and-type comparison. In particular this entire geometric quotient is finite.

## How the recovery is proved

1. The actual incident solids supply 56 spherical triangles and 336 ordered flags at any material vertex. A normalized frame and an exact backtracking proof put the triangle set in one of 35 literally enumerated positions. These positions represent exactly six spherical link classes. Their ordered perpendicular-vertex-pair counts distinguish them. The proof marks all three ranks that fix the vertex and the seven ordered metric types on the original 336 rows. [Recognition](local_fan_archive.md) · [Physical marks](physical_coordinate_mark.md)
2. For each of the one-cap, adjacent-two-cap, three-cap and opposite-cap links, the actual ambient site stabilizer picks one of the 6, 5, 6 or 16 literal subgroup tables. On that table the quotient by true ambient flag symmetry is bijective with the original numbered states. The other two links have forced rank-zero behavior even if one starts with a smaller group of symmetries. They recover their respective original presentations and each has a unique vertex-transitive global extension in the specified family. [Typed subgroups](local_link_groups.md) · [Quotient labels](local_quotient.md) · [Forced extensions](local_link_forced.md)
3. The physical change of endpoint along a material edge acts on an entire cyclic fan of incident flags. One target flag determines the transport of all the others. The finite proof checks 26,428 resulting chart–subgroup combinations against the original packed dictionaries. In 4,650 cases one named source would have two different targets, which cannot occur for an actual endpoint involution on the bijectively numbered ambient states. In the remaining 21,778 incidences a literal option agrees on its whole domain. These figures count chart–subgroup incidences and need not count distinct options. [Chart proof and independent reproduction](physical_chart_dictionary.md)
4. Two options agreeing with physical rank zero and active on the same lane have the same ID. The agreeing options therefore form an exact cover. The strengthened `ordinary_selector` theorem retains the exact site subgroup, its original index, the accepted list and the equality of its packed rank-zero word with the physical action on every flag state. The assembled action has the edge involutions, commuting ranks and polygon returns of the physical flag gallery. The original selection program accepts the resulting option list. Agreement of all rooted observations gives a single ambient motion taking the whole physical tiling to that original development. [Cover and global comparison](physical_chart_recovery.md) · [Gallery rigidity](arbitrary_gallery_equivalence.md)

`no_opposite` excludes an opposite-cap vertex in an eligible tiling by recovering an accepted selector on one of its 16 original tables, all of which have empty output. Vertex transitivity is essential to this argument. The question for arbitrary nontransitive families is separate.

## From recovery to the exact count

The 10,242 named models already have 10,242 distinct full ambient classes. There are exactly 10,612 proper classes over them, since 370 split into mirror pairs. For arbitrary eligible tilings both equalities reduce to a finite condition on the original selectors. Every raw selector at base zero must agree with one of the named models in its four-rank metric observations. All base choices give the same full class. [Named count and orientation](archive_geometric_counts.md) · [Raw comparison](original_raw_comparison.md)

The original marked sum is exactly 89,868 over all 35 tables. Every original position has a checked named assignment. Applying the geometric count implication to that sum proves both unrestricted cardinalities for all eligible tilings. [Final theorem and replay](fixed_metric_census.md) · [Marked sum](OriginalMarkedCensus.lean) · [One-cap certificate](p05_central_bounds.md)

## Replay the geometric converse

Use the repository's pinned Lean 4.24.0 and mathlib environment. From `formal/`, with the original private proof inputs present, run

```sh
lake env python -B original_geometric_replay.py /tmp/coxeter-physical-converse
```

The driver first reconstructs 1,231 Lean source files from the physical spherical search, coordinate charts, symmetries, original subgroup quotients and original option dictionaries. It checks the count and the SHA-256 of their sorted names and component digests, `494e48f8e4eab683689761f6834878c1db6dcb92d5805ba4b1aed91475250492`. It then kernel-checks the transitive project source closure of `GeometricSuppliedConverse`, one process at a time. A rerun in the same directory can reuse upstream proof objects with matching transitive source fingerprints. Use `--emit-only` to reproduce just the source inventory, or `--module GeometricOriginalRecovery` to replay the geometric argument with the chart-table lemma explicit as a hypothesis. The numerical dictionaries also admit disjoint bounded workers. [Parallel dictionary replay](physical_chart_dictionary.md)

The terminal transitive project source closure has 1,372 modules and fingerprint `cf2606b30a2b7e7b38221fdf3fe7d012a67a3ee45e16836a6c7e83686d315036`. In the split replay, 1,137 had the recursive source receipts of the geometric implication, 234 additional modules had source- and object-matching chart receipts, and the terminal module was compiled from its source. The chart audit also checked the compiler, its 567 directly imported object references, and every chart proof log. The chart receipts overlap the geometric implication for shared prerequisites. Recompiling the terminal source against only the recursive geometry and audited chart directories produced the same object byte for byte (SHA-256 `7a94064dec8eea8c7f96cd29e706a5e07a4e3b1eac53da051757cd63c624d103`). This review used one set of numerical kernel checks plus source and object audits.

The kernel validates the generated proof terms. All terminal declarations report only `propext`, `Classical.choice` and `Quot.sound`. The terminal motion and selector are existence theorems for arbitrary real input families.

## Joining the archive counts

`ArchiveAmbient.Certified.full_iff_two` and `proper_iff_two` prove that the two unrestricted claimed cardinalities are each equivalent to `CoversTwo`. This proposition quantifies only over actual original raw selector output on `p0_5` and `p1_4`, at flag zero, and asks for a named record in the same ambient class. `two_iff_compare` replaces each such geometric congruence by the finite four-rank comparison, for any choice of original presentations of the named records. `finite_proper` and `lower_cardinalities` prove finiteness of both unrestricted quotients and their ordinary numerical lower bounds of 10,242 and 10,612.

Build the [named ambient and orientation release](archive_geometric_counts.md), [small-table projections](archive_coverage.md), and [three-cap original count and projections](p25_sparse_final.md). The terminal join can use the geometric converse and its generated modules in one checked directory. From `formal/` run

```sh
lake env python -B original_geometric_replay.py /tmp/coxeter-physical-converse \
  --module GeometricSuppliedConverse --module EndpointRawChoice
lake env python -B original_census_join.py /tmp/coxeter-census-join \
  --dependency /tmp/coxeter-physical-converse/checked \
  --dependency /tmp/coxeter-oriented-geometry --dependency /tmp/coxeter-ambient \
  --dependency /tmp/coxeter-ambient/arithmetic --dependency /tmp/coxeter-ambient/static \
  --dependency /tmp/p25-sparse-join --dependency /tmp/coxeter-coverage
```

Add the checked transitive object directories of split releases with repeated `--dependency` arguments. The local defaults in the driver correspond to the component proof notes. `--stage settled`, `--stage geometric` and `--stage combined` isolate respectively the 33-table projection theorem, the physical count criteria and the final two-table equivalences. The bounded terminal replay used 3,202,620 KiB of sampled RSS for `ArchiveGeometricConverse` and 2,919,004 KiB for `ArchiveRemainingCensus`. Each terminal declaration reports only `propext`, `Classical.choice` and `Quot.sound`.

`counts_of_bounds_and_banks` proves the following sufficient route. Supply the two upper inequalities on the literal original output lengths, 28,354 on `p0_5` and 29,160 on `p1_4`, and prove archive coverage on every position of each of the corresponding original positive-column banks. Both unrestricted geometric counts then follow. `counts_of_marked_total` permits the single equality `markedTotal = 89868` in place of the two upper inequalities. Distinct certified positive masks and the length bound prove that the original output and the bank permute one another, including multiplicities. The two new roots use only the three standard axioms above. The isolated bounded replay used 4,645,836 KiB of sampled RSS. Use `--stage banks` for these roots, with the [marked count release](trivial_stabilizers.md) in the search path.

## Earlier reduction to two marked upper bounds

`ArchiveCensusTwoBounds.lean` supplies both `BankCovered` premises with unconditional geometric theorems. All 28,354 one-cap and 29,160 adjacent-cap positive positions are accounted for, bringing named coverage to all 89,868 listed raw positions over the 35 tables. [Full positive projection package](adjacent_one_archive_projections.md)

`Census.ArchiveAmbient.Certified.counts_of_two_upper` has exactly two hypotheses, `(fullSolutions p0_5).length ≤ 28354` and `(fullSolutions p1_4).length ≤ 29160`. Its conclusion is `Geometry.CensusClaim ∧ Geometry.OrientedCensusClaim` for actual eligible geometric tilings. Equivalently, `counts_of_raw_upper` takes a single sufficient bound `markedTotal ≤ 89868`. The matching lower bound is already checked. Failure of either geometric count would force more than 89,868 original raw markings (`extra_raw_of_failed_count`). An excess of raw markings could still represent known ambient classes.

For the terminal replay add the three [projection releases](adjacent_one_archive_projections.md) and their prebuilt paths, then run the following. The local defaults include the generated numerical and geometric projection packages.

```sh
lake env python -B original_census_join.py /tmp/coxeter-census-join --stage upper \
  --dependency /tmp/coxeter-physical-converse/checked \
  --dependency /tmp/coxeter-projection-proper --dependency /tmp/coxeter-projection-orbits \
  --dependency /tmp/coxeter-projection-switches --dependency /tmp/coxeter-projection-identity \
  --dependency /tmp/coxeter-projection-columns
```

The initial isolated join used 3,537,604 KiB peak sampled RSS in 93.3 seconds. All five printed roots use only the three standard axioms.

## Eleven explicit fiber bounds

`raw_total_iff_eleven` combines the proved one-cap chart-2 count of 378 with the adjacent-cap fiber equivalence. The original marked total is 89,868 exactly when all eleven bounds in the following table hold. A one-cap entry counts selections containing the indicated chart. An adjacent-two-cap entry counts selections containing both its row chart and its column chart. All option IDs are zero-based.

| Original table and row | Upper bound | Column 410 | Column 411 | Column 413 |
|---|---:|---:|---:|---:|
| One cap, chart 1 | 21,406 | | | |
| One cap, chart 3 | 3,096 | | | |
| Adjacent caps, chart 1 | | 1,128 | 16,096 | 3,348 |
| Adjacent caps, chart 2 | | 4,016 | 496 | 16 |
| Adjacent caps, chart 3 | | 376 | 2,724 | 368 |

The known lower bounds already reach every entry. On the adjacent-cap table the entries sum to 28,568, and the four completed nonempty fibers supply a further 592. On the one-cap table the two chart-2 fibers have 89 and 100 literal selections. The checked relabeling gives the exact chart-2 count `2*(89+100)=378`. The chart-3 entry can be refined into 121 unblocked bounds of size at most 220. [Adjacent-cap necessity proof](p14_direct_four.md) · [One-cap chart-2 replay](p05_chart2_completed.md) · [Chart-3 refinements](p05_chart3_frontier.md)

`counts_of_eleven` concludes both geometric cardinalities from these bounds. A failure of a bound would force more literal markings. Extra markings would require geometric comparison with the named archive to decide whether any additional ambient class exists.

Using the preceding terminal dependencies, supply the checked chart-2 and adjacent-pair directories and run

```sh
lake env python -B original_census_join.py /tmp/coxeter-census-join --stage p14nine \
  --dependency /tmp/p14-four
lake env python -B original_census_join.py /tmp/coxeter-census-join --stage p05joint \
  --dependency /tmp/p05-chart2 --dependency /tmp/p05-chart2/full-left \
  --dependency /tmp/p05-chart2/full-right
lake env python -B original_census_join.py /tmp/coxeter-census-join --stage fibers \
  --dependency /tmp/p14-four --dependency /tmp/p05-chart2 \
  --dependency /tmp/p05-chart2/full-left --dependency /tmp/p05-chart2/full-right
```

The chart-2 and three-cap releases individually introduced a seed-transport lemma with the same Lean declaration name and different signatures. `P05Chart2Joint` imports the general seed transport from the three-cap release and uses the complete, unchanged left and right arithmetic roots. Its checked 378 equality coexists with the full three-cap count in the terminal theorem. Pass split transitive directories with repeated `--dependency` options as in the component replays.

Both terminal roots print only `propext`, `Classical.choice` and `Quot.sound`. Two terminal compilations against the checked imports took 26.31 and 23.79 seconds, with maximum sampled RSS of 5,348,396 KiB. The second used an empty output directory. Both emitted the identical 55,160-byte Lean object with SHA-256 `fa21da348daecf8ce8ab6ecb6ce4de13a664f9bd686becb136c0270a559bfca5`.
