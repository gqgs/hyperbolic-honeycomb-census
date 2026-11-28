# Three exact arithmetic targets for the original one-cap table

All three bounds below have matching Lean-checked upper and lower certificates. The complete original one-cap count is 28,354. The sections record the intermediate reductions and the final original-table theorem. [Exact one-cap count](P05OriginalCount.lean) · [Unrestricted geometric theorem](fixed_metric_census.md)

Let `N s` count all original one-cap markings containing every chart in the zero-based seed list `s`. Lean proves that the original table has exactly 28,354 markings if and only if the following three upper bounds hold.

| Seed | Required upper | Certified lower |
|---|---:|---:|
| `[3]` | 3,096 | 3,096 |
| `[1,347,351,49,95,389]` | 13,840 | 13,840 |
| `[1,347,351,51]` | 1,364 | 1,364 |

The two longer seeds are called `central` and `side` in the declarations. The original chart-1 decomposition gives `N [1] = N [2] + N [3] + N central + 3 * N side`. With the previously certified `N [2] = 378`, the three displayed values sum with their multiplicities to 21,406 on chart 1. The original first-row decomposition and its matching lower bounds make every displayed upper necessary. [Original chart-1 identity](P05Chart1Reduction.lean) · [Exact equivalence](P05CentralBounds.lean)

The long-seed lower bounds reuse the 28,354 distinct, previously accepted positive columns. Lean verifies that the two stored bit words equal the appropriate intersections of the original columns. Their populations are certified by repeated bisection, using direct kernel reduction on blocks of at most 128 bits or on uniform blocks. The source contains every numeral and subcount. The bit-population proofs report only `propext`. The original-table equivalence reports `propext`, `Classical.choice` and `Quot.sound`. [Population certificate](P05CentralPop.lean) · [Binding to original counts](P05CentralLower.lean)

## Reproduction

Use the pinned Lean 4.24.0 compiler. Rebuild the chart-1 decomposition and compatible chart-2 root as described in the private proof package. The standard join driver accepts additional `--dependency` arguments for their transitive object directories.

```sh
python -B p05_chart1_reduction.py --output /tmp/chart-one
python -B original_census_join.py /tmp/central --stage p05centralPop --lean /path/to/lean
python -B original_census_join.py /tmp/central --stage p05centralLower --lean /path/to/lean \
  --dependency /tmp/chart-one --dependency /tmp/positive-bank
python -B original_census_join.py /tmp/central --stage p05central --lean /path/to/lean \
  --dependency /tmp/chart-one --dependency /tmp/chart-one/exclusion \
  --dependency /tmp/compatible-chart-two
```

The population, lower-bound and equivalence modules took 9.35, 1.11 and 3.42 seconds in the local replay. Their sampled peak RSS was 694,252, 635,012 and 1,806,060 KiB, respectively. These results characterize the remaining one-cap computation. The kernel has since verified the upper bound of 1,364 and hence its exact equality. The chart-3 and central upper bounds are the two remaining obligations. [Side theorem and replay](p05_chart1_side.md)

## Geometric statement

`Census.ArchiveAmbient.Certified.Central.raw_iff` takes the original adjacent-cap upper of 29,160. Under that hypothesis the 89,868-marking total is equivalent to the three bounds displayed above. The companion theorem `counts` uses those hypotheses to prove both cardinalities of actual eligible tilings. Its joint physical import checked in 64.81 seconds at 3,749,756 KiB and reported only the three standard axioms. [Physical theorem](ArchiveCensusCentral.lean)

```sh
python -B original_census_join.py /tmp/central-physical --stage central --lean /path/to/lean \
  --dependency /tmp/previous-physical-join --dependency /tmp/central \
  --dependency /tmp/chart-one --dependency /tmp/chart-one/exclusion \
  --dependency /tmp/compatible-chart-two
```

## Checked subproblems

The original upper for `[1,347,351,51,419]` is 72. The certificate binds 4,286 source and candidate-exclusion clauses to the original selector, then checks 1,346 learned clauses with 26,146 antecedents. The larger 1,364 target omits option 419. [Semantic bridge](P05Chart1Fiber.lean)

Lean also proves the exact original count for `[245,97,49,3]` is four. The upper uses 2,063 input clauses and 954 learned clauses. The lower comes from the existing positive bank. Both subproblem terminals report only `propext`, `Classical.choice` and `Quot.sound`. [Four-marking equality](P05C3FourExact.lean)

```sh
python -B p05_chart1_fiber.py p05_chart1_pilot.json.xz /tmp/p05-side-pilot --run --resume
python -B p05_c3_four_replay.py --output /tmp/p05-four
```

## Exact two-seed criterion

After composing the side equality, `Census.P05TwoSeeds.original_iff` proves without hypotheses that the length of `fullSolutions p0_5` is 28,354 if and only if both `N [3] ≤ 3096` and `N central ≤ 13840`. Lean checked this terminal module in 5.74 seconds at 1,818,836 KiB sampled peak RSS. Its axiom report is `[propext, Classical.choice, Quot.sound]`. [Two-seed theorem](P05TwoSeeds.lean)

Use `original_census_join.py /tmp/central --stage p05two` with the previous central, chart-two and side proof directories supplied as dependencies. If the side proof used the fast input pages, include their library as well.

## Central count and remaining input

The two-seed condition is also equivalent to the complete raw total of 89,868 across all 35 original tables. `Census.OriginalMarkedCensus.total_iff_two_seeds` imports the full adjacent- and three-cap proofs, and its axiom report lists `propext`, `Classical.choice` and `Quot.sound`. The numerical join checked in 384.86 seconds at 1,942,948 KiB sampled peak RSS. Run `original_census_join.py WORK --stage markedTwo` with the three completed numeric packages. [Full marked criterion](OriginalMarkedTwoSeeds.lean)

The central seed now has exactly 13,840 original markings. The kernel checked all original clauses, both generator images of every proposed key, every propagation step and the original multiplicity bound. The independent set-valued checker also verified all 629,480 antecedents. With the side equality, this leaves the chart-3 upper of 3,096. [Central theorem and replay](p05_mixed.md) · [Independent checker](p05_mixed_set_audit.py)

The single-seed release theorem `Census.P05OneRemaining.original_iff` is the equivalence between the original length of 28,354 and `N [3] ≤ 3096`. A fresh terminal compilation took 5.44 seconds and 2,031,532 KiB sampled peak RSS. It uses the same three standard axioms. Run `original_census_join.py WORK --stage p05one` with the original central, side, fast input and positive-lower packages. [Single-seed theorem](P05OneRemaining.lean)

## Complete original one-cap table

`Census.P05OriginalCount.exact_count` proves `(fullSolutions p0_5).length = 28354` without hypotheses. The chart-3 refutation checks 929 pages of deductions and 421 pages of original predicates and keys. `Census.P05OriginalCount.first_row` proves the exact chart-1, chart-2 and chart-3 counts of 21,406, 378 and 3,096. Chart 1 and chart 3 supplied the two outstanding one-cap bounds among the original eleven. The terminal check took 11.34 seconds at 2,573,756 KiB sampled peak RSS. Both declarations report only `propext`, `Classical.choice` and `Quot.sound`. [Original one-cap theorem](P05OriginalCount.lean) · [Chart-3 certificate](p05_c3_terminal.md)

The other nine bounds are the complete adjacent-cap matrix. Combining the 28,354 one-cap, 29,160 adjacent-cap and 31,912 three-cap markings with 442 on the smaller tables gives 89,868 original markings across all 35 tables. [Adjacent-cap table](p14_remaining_fibers.md) · [Three-cap table](p25_sparse_final.md)

The terminal `Census.OriginalMarkedCensus.exact_total : markedTotal = 89868` passed in 35.56 seconds at 4,550,168 KiB sampled peak RSS. Its only reported axioms are `propext`, `Classical.choice` and `Quot.sound`. [Complete original marked census](OriginalMarkedCensus.lean)
