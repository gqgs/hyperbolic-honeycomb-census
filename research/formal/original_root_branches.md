# The nine remaining original chart inequalities

For each unrestricted table, Lean proves that the proposed full marked count is equivalent to the three displayed upper inequalities on the original selector. The entries below are numbers of original selector lists containing one specified chart. Every displayed value already has a kernel-checked matching lower bound.

| Original table | Original compulsory row | Unrestricted branch upper inequalities | Marked count if and only if they hold |
| --- | --- | --- | ---: |
| `p0_5` (one cap) | 0 through 5 | chart 1 ≤ 21,406; chart 2 ≤ 378; chart 3 ≤ 3,096 | 28,354 |
| `p1_4` (adjacent two caps) | 0 through 3 | chart 1 ≤ 21,156; chart 2 ≤ 4,528; chart 3 ≤ 3,476 | 29,160 |
| `p2_5` (three caps) | 258 through 263 | chart 259 ≤ 26,960; chart 260 ≤ 448; chart 261 ≤ 2,028 | 31,912 |

The terminal declarations are `Census.P05Relabel.raw_iff_three`, `Census.P14RootBranches.raw_iff_three`, and `Census.P25Relabel.raw_iff_three`. The aggregate theorem `Census.markedTotal_iff_nine` proves that the conjunction of all nine upper inequalities is equivalent to 89,868 original marked selectors across all 35 tables. The first and third compulsory-row sums have coefficients 1, 2, 2. The middle sum has coefficients 1, 1, 1. The zero branches follow from the original-chart obstruction for chart 0 in each of the first two tables and chart 258 in the third.

`EndpointTransportWide` verifies a relabeling on every one of the 336 flag states and all option charts, including the 10-bit fields required for the 528-option one-cap table. It transports each complete accepted selector, recovers the destination row order, and proves pointwise equality of the permuted endpoint. The inverse index on every option makes the induced map on raw masks injective. Applying the resulting count inequality along each orbit in both directions proves the coefficients in the two weighted sums. The one-cap proof also transports the earlier chart-9 zero and chart-33 count of two, giving those exact counts at six chart positions apiece. The three-cap proof needs only the involution that interchanges 260 with 263 and 261 with 262.

The positive branch counts use population counts on the already certified option columns and their strict ordering. The proof uses the original selector membership theorem for every row position. It does not rerun the earlier acceptance computations. [Branch-counting proof](trivial_search_branch_counts.md) · [Geometric upper packets](trivial_search_upper.md)

## Replay

Run in `formal/` under the pinned Lean 4.24.0 and mathlib. Supply the previously checked endpoint release, positive release, and the original zero-branch and chart proofs needed by the chosen table. Use repeated `--deps DIR` for a split build. The one-cap case needs the two complete chart proofs and cached zero exclusions. The adjacent case uses `P14RootZero`. The three-cap case uses `trivial_search_global_original_results` and its signed-bank and forest dependencies. [One-cap chart replay](p05_upper_cached.md) · [Three-cap original results](trivial_search_global.md) · [Positive release](archive_realization.md)

~~~sh
lake env python -B p05_wide_symmetry.py /tmp/raw-one --table p0_5 --build \
  --lean "$(command -v lean)" --deps /tmp/coxeter-physical \
  --deps /tmp/coxeter-positive/kernel --deps /path/to/dead-options \
  --deps /path/to/checked-one-cap-charts --deps /path/to/one-cap-rules
~~~

Use the same command shape for `--table p1_4` or `--table p2_5`, substituting the relevant object directories. The numerical checks use `decide +kernel`. All three terminal roots report only `propext`, `Classical.choice` and `Quot.sound`. A full Lean upper proof for any of these tables still needs to establish its three branch inequalities or the equivalent whole-root bound.
