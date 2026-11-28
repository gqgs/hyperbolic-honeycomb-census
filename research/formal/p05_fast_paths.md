# Faster original polygon checks for the one-cap census

`Census.P05FastPaths.compact_eq` proves that the optimized compact-clause checker equals the original one for every hint, raw clause, set of candidate blockers and blocker bound. `quick_eq` gives the corresponding identity for the full chart-3 input predicate, including comparison of the signed clause word. Both are unconditional equalities of Boolean functions at their arguments.

Lean first checks 528 option records against the original domain and endpoint fields, and 336 packed rows against the original ten-bit polygon index. An out-of-range option or index row uses the original lookup. The proof identifies the resulting active tests, predicted endpoints, polygon walks, final index lookup and complete signed implication test with their original definitions. Nonpolygon hints use the original checker directly. Both semantic equality roots report only `propext` and `Quot.sound`. [Polygon and compact-clause equality](P05FastGeometry.lean) · [Chart-3 adapter](P05FastPaths.lean)

The controlled comparison used the same 192 original polygon clauses beginning at row 1,728 of the four-marking subproblem, under the same Lean 4.24.0 compiler and single-worker command. The baseline took 43.06 seconds. The optimized check took 6.90 seconds and returned the original page proposition. A second check through the final split module graph took 6.78 seconds. The distributed benchmark command independently returned 6.89 seconds for the optimized proof and 41.78 seconds for the baseline. These measurements apply to this all-polygon page. Total replay time depends on the source and arithmetic mix.

```sh
python -B p05_fast_paths.py /tmp/p05-fast
python -B p05_fast_paths.py /tmp/p05-fast-bench --benchmark-four /tmp/p05-four
```

Use `--geometry-only` for the light compact-clause interface. Repeated `--dependency` arguments supply any prerequisites outside the standard local object directories. For the benchmark, supply the checked directory produced by `p05_c3_four_replay.py`. The six-module source manifest from the cold build is `ca4bb65038d1cf4472f04b783eb0589266947fa087fde637b4430a7ca9fc45b9`.
