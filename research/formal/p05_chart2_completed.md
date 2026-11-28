# Exactly 378 unrestricted chart-2 selectors in p0_5

Lean 4.24.0 proves

```lean
Census.P05Chart2.unrestricted :
  Census.TrivialMask.count Census.p0_5 (2^2) = 378
```

This counts every entry of the original `Census.fullSolutions p0_5` containing zero-based chart 2, with the multiplicity of the original selector enumeration.

| Required charts | Exact count | Geometric deduction records | Certified original row splits |
|---|---:|---:|---:|
| 2 and 50 | 89 | 92,765 | 5,510 |
| 2 and 51 | 100 | 85,988 | 4,693 |

`P05Chart2Unrestricted.lean` proves `pair50_exact` and `pair51_exact` by joining the two unrestricted upper bounds to the previously checked positive witnesses. The earlier row decomposition gives `N(2) = 2 (N(2,50) + N(2,51))`. Thus the count is `2 (89 + 100) = 378`. Both arithmetic roots and all three final equalities report precisely `[propext, Classical.choice, Quot.sound]` under `#print axioms`.

Each upper-bound certificate checks original polygon and chart-domain deductions, row splits, and the at-most-one bound at fully met rows. The final induction checks that every prior record used by a deduction has a smaller index. The proof applies to the finite original chart-2 fiber. Classification of geometric tilings requires the additional correspondences of the larger project.

## Reproduction

Use the formal directory and the upstream Lean environment in `p05_chart2_replay.md`. The geometric deduction hints, generated Lean sources and numerical archives are reproducible from the committed source.

```sh
sha256sum -c p05_chart2_completed_sources.sha256
sha256sum -c p05_chart2_right_sources.sha256
sha256sum -c p05_chart2_sources.sha256
python -B p05_chart2_checkpoint.py
python -B p05_chart2_whole.py
```

The final command builds both complete branches serially and then the three equalities. With both arithmetic roots already checked, `python -B p05_chart2_whole.py --join-only` rechecks the final module.

The following path uses the same canonical Lean sources and checks the independent right equality first.

```sh
python -B p05_chart2_checkpoint.py
python -B p05_chart2_right_exact.py
python -B p05_chart2_parallel.py --cut 55
```

A single coordinator owns each output directory. It splits the left interval across 208 prefix pages and 143 suffix pages. Both groups import only shared definitions and the certified lookup. The recorded run verified source and object hashes for 54 shared prerequisites and all 351 arithmetic pages before passing them to the canonical root. Each worker enforces a 900 MiB anonymous-memory limit. The coordinator releases the suffix worker below 3.5 GiB of available system memory and resumes it from its receipt journal above 4.5 GiB. Receipts control caching and handoff. A fresh build checks every finite computation in the Lean kernel.

| Complete input | Minimized packet SHA-256 | Canonical source manifest SHA-256 |
|---|---|---|
| 2 and 50 | `02b952d52b1b817b3aef106fa7e02d5ba7bf675fc67b0352334f7fdc7f8537a7` | `a92b4a297d2bc5d2182089a50c4d7a8068a017258a50bc591c5b268d6ea59514` |
| 2 and 51 | `169b66c20b4556479900369f51624531b3c72d33f2fd54858ea3e805f68b6e56` | `33eee3beed79c8592b3615958771750f05881e5cf342969e685c4daf09f7e48b` |

The source digests hash the concatenated `sha256sum` lines for 406 left and 363 right modules sorted by module name, including the four checker prerequisites. The independent C++ and Python split-tape checks in `p05_chart2_replay.md` give a further route to the chart-2 upper bound.
