# Reusing geometric contradictions in the one-cap upper proof

Lean proves two complete one-option subproblems for the original table. Every selector containing chart 9 is impossible. Exactly two selectors contain chart 33. The hypotheses specify a single original option in each case.

| Initial option | Arithmetic nodes | Cached impossible masks during proof generation | Lean declarations | Exact completion count |
|---|---:|---:|---:|---:|
| 9 | 44 | 738 | 1,609 | 0 |
| 33 | 54 | 849 | 1,719 | 2 |

`P05UpperReuse.lean` proves two rules for arbitrary finite selector problems. An impossible mask excludes any seed containing it. Also, a compulsory row yields a new impossible seed if every row choice already contains a certified impossible mask. The proof of this second rule can discard every assumption unused by all the child witnesses.

The generator proposes a row from the actual `Tables.lean` instance. For an omitted option it first searches previously proved zero masks, then tests original domain intersections and polygon implications. The ordinary row-sum proof still checks every alternative of the original row. Each terminal equality to one checks its original complete marking. The Lean conclusions are `Census.P05UpperRows.Chart9.completions` and `Census.P05UpperRows.Chart33.completions`. Each proof reports only `propext`, `Classical.choice` and `Quot.sound`.

The earlier `Census.DeadOptions.ExpandedCheckpoint.counts` and the three `*_prune` theorems certify 63, 44 and 57 distinct excluded options for `p2_5`, `p1_4` and `p0_5`. Chart 9 is absent from the earlier 57-member `p0_5` list. Together the earlier results and `Chart9.completions` give 58 excluded options for this table, or 165 across the three tables. The chart 33 theorem gives an exact positive conditional count.

## Frequency and coverage in the whole tree

A support trace through the complete 28,354-upper packet found 1,679,245 different impossible candidate masks. Retaining only inclusion-minimal members of this generated family left 954,333. This is a measurement of this proof method. It does not give a lower bound on the size of a possible proof.

Among the 100 most frequently assigned minimal masks, 87 admitted a direct proof using polygons or domain overlaps. The previously checked singleton exclusions for charts 6, 16 and 19 supplied three more. The file `p05_upper_hotcores.txt` lists these untrusted candidates. Lean proves `Census.P05UpperRows.Hot.prunes` for every extension of each of the 90 masks. The separate Python coverage pass reads the original 124,012-byte packet and tests these masks against the ancestor choices plus the proposed next option. It finds 863,741 already omitted alternatives and 4,103 retained child subtrees whose seeds the cached masks exclude. These counts describe positions in the tree and are not numbers of additional solutions.

The root upper bound remains independently verified by the C++ and Python checkers in `p05_upper_rows.md`. A kernel proof of all the remaining omitted-branch and terminal obligations is still open.

## Reproduce

Run from `formal/` with the pinned Lean 4.24.0 toolchain. These commands regenerate the direct core proofs, recalculate the coverage, rebuild the two exact whole-chart proofs, and check the input and source digests.

```sh
python -B p05_upper_hotcores.py --lean
python -B p05_upper_cache_replay.py
sha256sum -c p05_upper_cache_sources.sha256
```

The chart-source manifest records each of the 55 regenerated chart modules, including the two public theorem modules. Check those generated sources after the build with this command from `formal/`.

```sh
(cd .p05-upper/cached-release/charts && sha256sum -c ../../../p05_upper_chart_generated.sha256)
```

For the earlier 63/44/57 singleton certificate, run the following from `formal/`. The supplementary chart and core proofs above rebuild their own direct dependencies.

```sh
python -B dead_options_replay.py
python -B dead_options_split_replay.py --dependency .dead-options/release
```

The optional profiling run independently re-extracts the positive assumptions actually used in each contradiction, discards supersets, and verifies the choice of the 90 displayed cores. It needs a C++17 compiler and approximately 60 MB of temporary disk.

```sh
python -B p05_upper_cache_profile.py
```

The quantitative geometric packet, both complete chart proofs and the global core facts use no unverified positive solution list or candidate blocker.
