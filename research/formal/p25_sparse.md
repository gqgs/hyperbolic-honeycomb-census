# The symmetry-reduced quantitative forest for `p2_5`

All chart IDs here are zero based. For a seed (D), (c(D)) counts the records in the original `fullSolutions p2_5` list which contain every option of (D). List multiplicity is essential.

The exact conservation identity is

```text
raw = c([365,269,259]) + 3 c([270,259]) + 3 c([271,259]).
```

`WideCompatible.seed_count_le` acts on the entire seed. A valid source selector maps to a destination selector in its normalized row order. Mapping that list back recovers the original option mask, so a destination branch cannot undercount the source branch. Applying inverse words supplies the required equalities. Two independently checked transpositions generate the six chart permutations used in the search. Every actual use of symmetry checks a concrete transported mask equality.

The root row is `[258,259,260,261,262,263]`. A prior geometric certificate excludes 258. The row at index 16 is `[260,261,268,269,270,271]` and the row at index 29 is `[262,263,270,271,364,365]`. Charts 268 and 364 are images of 258 and are also excluded. Selecting either 260 or 261 forces 365 in row 29. The other four alternatives already conflict in rows 14 or 16. Chart transport then identifies the full 260 and 261 branches with the 270 and 271 subbranches of 259, respectively. Selecting 259 and 269 also forces 365. `P25SeedSym.raw_three_inside` proves the resulting coefficients by exact row partitions. `P25SeedClosed` supplies the previously verified zero-chart premise.

The projected forest has 51,845 nodes. The reduced root uses actual subcounts at nodes 36719, 37883 and 41773. The compiler traverses the graph in postorder, permits a transport only to an earlier seed in the same explicit orbit, and stops at three signed subtrees of the original checked forest. They are node 13 with bound 4, node 24862 with bound 636 and node 24863 with bound 16,880. It emits 7,758 direct node tests, 52 transport substitutions, 1,252 local regions, and 164 numerical source pages. At each region boundary, the quantified obligation is the upper bound for that particular branch in the original selector. Each omitted chart in a split needs its own signed negative clause. Every positive terminal is checked against all 30 original rows. The largest absolute signed-clause ID in the new numerical packet is 457853. The three earlier grafts use IDs below 135856.

The arithmetic consequence `TrivialForest.P25Sparse.upper` has explicit hypotheses `Signed` and `Grafts`. `Signed` ranges over original marked selectors and the fixed signed dictionary on IDs below 457854. `Grafts` has one zero-chart and three separate upper-count fields. `P25SparseGrafts` discharges them using the earlier canonical signed-subtree checks and the verified geometric original-clause bank. A separate terminal theorem can combine the resulting upper with the positive-lane lower, whose 31,912 distinct selectors were certified independently. Each theorem concerns the finite marked endpoint table.

From `formal`, with the pinned Lean 4.24.0 executable and dependent object directories on `LEAN_PATH`, issue

```sh
python -B p25_sparse_replay.py prepare .p25-sparse-release
python -B p25_sparse_replay.py verify "$LEAN" .p25-sparse-release --stage all --jobs 2
```

The named stages are `symmetry`, `base`, `canonical`, `topology`, `numeric`, `logic` and `grafts`. The canonical stage checks the original signed regions through P0590. The topology stage stitches 564 named node-ID bounds, each directly reduced over at most 300 nodes, in 33 modules. It establishes the node-24863 bound with 793,676 KiB RSS in the recorded final module. They reuse `P25RelabelG2` from the wide-chart package, the canonical slim signed bank, the forest package, the checked P0078 RUP frontier, and the unconditional original signed-clause bank. The topology stage generates `P25Bound24863` for the graft stage. A prior monolithic expansion of the same forest exceeded 2 GiB true RSS. The staged proof reuses all 591 canonical signed receipts. The graft stage emits both `P25SparseGrafts` and `P25Original24863`, the latter supplying the 16,880 upper needed by the positive branch-intersection package. The numerical stage accepts an empty solver environment. The compiler reads `p25_forest.xz`, whose SHA-256 is pinned; proposed cuts, transports and signs are checked by the Lean kernel.
