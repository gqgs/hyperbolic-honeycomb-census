# Unrestricted one-cap chart-1 side count

For the original table `p0_5`, the branch requiring charts `[1,347,351,51]` contains exactly **1,364** entries of `fullSolutions p0_5`, counted with their original multiplicities. The Lean theorem is `Census.P05Chart1.side_exact` in `P05Chart1SideExact.lean`. Together with the original chart relabelings in `P05Chart1Reduction.lean`, these three symmetric side branches contribute 4,092 entries to chart 1.

The upper bound is independently usable as `Census.P05Chart1.P05F1x347x351x51.originalUpper`. Every proposed key meets every compulsory row. An original selector outside those keys would satisfy all the negative key clauses. The original row, overlap and polygon clauses then imply the negative of the required seed by reverse unit propagation. `FiberComplement.bound` turns that contradiction into an upper bound on the original list, and `P05CentralLower.lean` supplies the matching lower bound. Proposed keys need neither a validity proof nor a uniqueness assumption for the upper bound.

| Required chart IDs | Upper | Geometric source clauses | Negative key clauses | Derived clauses | RUP references |
| --- | ---: | ---: | ---: | ---: | ---: |
| 1, 347, 351, 51, 419 | 72 | 4,214 | 72 | 1,346 | 26,146 |
| 1, 347, 351, 51 | 1,364 | 27,760 | 1,364 | 20,741 | 486,239 |

The full packet has 25 compulsory-row clauses, 6,593 overlap clauses and 21,142 polygon clauses. Both packets reach signed literal 1,055, so the replay allocates 11 bits to a signed chart literal. The Lean kernel checked every original-source predicate, every RUP step, the final negative seed and the final equality. Both terminal `#print axioms` outputs are `[propext, Classical.choice, Quot.sound]`. The Python generators, CaDiCaL and the list used to propose candidates supply proof data. The checked theorem does not assume their correctness.

## Replay

Use the pinned Lean 4.24.0 toolchain and the existing checked original-table, `FiberComplement`, `BitRupAbsolute`, and `P05CentralLower` dependencies. Run these commands from `formal/`. The canonical single-worker path recomputes the original predicates directly.

```sh
python -B p05_chart1_fiber.py p05_chart1_side.json.xz .p05-side-release --run --resume --exact
```

The optimized path first checks separate lookups against the original table. Its geometric pages have the same propositions as the canonical pages. It can be run serially.

```sh
python -B p05_fast_paths.py .p05-fast-release --geometry-only
python -B p05_chart1_fiber.py p05_chart1_side.json.xz .p05-side-release --run --resume --stage data
python -B p05_chart1_fast_pages.py .p05-side-release .p05-fast-release --forward
python -B p05_chart1_fiber.py p05_chart1_side.json.xz .p05-side-release --run --resume --exact
```

The two fast input partitions `--part 0/2` and `--part 1/2` can be checked on independent workers. The larger replay contains 228 geometric-source pages and 109 arithmetic pages. Measured peak anonymous memory among its Lean processes was 396,584 KiB. The 72-key pilot can be replayed with `p05_chart1_pilot.json.xz` and the same driver, omitting `--exact`.

To regenerate the 1,195,164-byte compressed side packet with the pinned solver, run the following command against the original `.trivial-search/p0_5.dead.cnf`, `.compact.facts` and `.masks` inputs. The expected SHA-256 is `fc8c0ae77c5b1b5acc54a5da94e00f33de6c3deb740310d39e275291cecf02de`.

```sh
python -B p05_chart1_propose.py side /tmp/p05-side-regenerated.json.xz
```

The result concerns one original marked-selector branch. Passing to geometric ambient isometry classes requires the separate development, recovery and quotient theorems.
