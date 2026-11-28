# The chart-3 reduction for the original one-cap table

Write `N(S)` for the number of original `fullSolutions p0_5` selections containing each chart in the zero-based list `S`. Lean proves

```text
N(3) = N(3,49,95) + N(3,49,97) + 2 N(3,50).
```

At row 14 the presence of chart 3 forces chart 351. The alternatives 4, 5, 348, and 349 overlap chart 3, and the earlier global certificate excludes 350. If 51 is also required, row 17 leaves only chart 389 after eliminating four overlaps and the already excluded 388. The order-six polygon at flag 2 then traverses charts 3, 389, 351, 51, 3 and forces 52; charts 51 and 52 overlap at flag 24. The certified original relabeling `c2` fixes 3 and exchanges 51 with 52 and 50 with 53. This leaves 49 and the doubled 50 at row 2. In the 49 branch, row 4 leaves 95 or 97. Its only further polygon obstruction occurs for chart 96: the path 3, 96, 3, 49, 3 forces 52, which overlaps 49.

The positive archive independently certifies at least 2,032, 864, and 100 selectors for the three terms. Thus `Census.P05Chart3.upper_iff` proves that the bound 3,096 is equivalent to the three individual matching upper bounds. All three residual upper bounds remain open in this checkpoint. The root decomposition and lower bounds do not assume an upper bound from the external row packet.

In `formal/`, with the pinned Lean 4.24.0 release, build the existing original table, wide transport, dead-option, branch-count and positive-witness dependencies described in [the chart-2 arithmetic replay](p05_chart2_replay.md). This reduction uses only its general refinement lemma and pair-transport lemma. It does not need the ongoing 89 or 100 upper-bound jobs. Recheck with

```sh
lake env python -B p05_chart3_replay.py
```

Custom upstream directories can be prepended using repeated `--dependency DIR` options. The sequential driver writes to `.p05-chart3` by default. The three source modules in dependency order are `P05Chart3Cut`, `P05Chart3Reduction`, and `P05Chart3Bounds`. Each geometric arithmetic conclusion uses only `propext`, `Classical.choice`, and `Quot.sound`.
