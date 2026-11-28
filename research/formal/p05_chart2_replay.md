# The unrestricted chart-2 fiber in p0_5

Let `N(S)` count original entries of `Census.fullSolutions p0_5` containing all zero-based charts in `S`. The Lean expression is `TrivialMask.count p0_5 (TrivialMask.mask S)`. All statements here concern this finite selector problem.

## Checked statements

The 98-module checkpoint gives `N(2) = 2 (N(2,50) + N(2,51))`, lower bounds 89 and 100 on the two terms, and an exact 16 on `{2,51,355,385}` and each of its five listed relabelings. A separate compact 1,406-record kernel replay confirms that subtree’s upper bound of 16.

`P05Chart2Refine.lean` proves that restrictions preserve a forced chart. In particular, every completion of either residual pair also contains 351 and 389. The order-six polygon starts at flag 144, follows charts `[2,i,2,i,351]` for `i=50` or `51`, and reaches flag 204. The original index sends its closing step to chart 389.

A shared 1,159-record Lean proof certifies three further zero bounds.

| Required charts | Export in `Census.P05Chart2.DAG.P05Chart2Three` |
|---|---|
| 2, 50, 351, 352, 389 | `left352` |
| 2, 50, 351, 358, 389 | `left358` |
| 2, 51, 351, 352, 389 | `right352` |

The numerical certificates use original chart-domain conflicts, original polygon continuations, proven absent singletons, original row partitions, and the at-most-one bound for a fully met row system. Each learned inequality must refer to an earlier record with an appropriate subset of required charts. The kernel checks this implication in `Census.P05Chart2.DAG.verify_sound`. The arithmetic optimization is proved equal to the original check. The optional binary-search lookup verifies all 528 original domains and all 528 packed lane values. The three numerical roots and the compact 16 root report `[propext, Classical.choice, Quot.sound]` from `#print axioms`.

## Reproduction

Work in `research/coxeter-generalization/formal` with the pinned Lean 4.24.0 and the existing wide-relabeling, positive-column, singleton-exclusion, and trivial-search upstream oleans. `p05_chart2_checkpoint.py --dependency DIR` accepts custom ordered upstream directories. The archived upstream construction is described in `p05_upper_rows.md` and `trivial_search_upper.md`.

```sh
sha256sum -c p05_chart2_sources.sha256
python -B p05_chart2_checkpoint.py
python -B -c "import p05_chart2_zeros as z; z.build('P05Chart2Cut', z.HERE); z.build('P05Chart2Refine', z.HERE)"
python -B p05_chart2_large.py 50 51 --output .p05-chart2/candidates
python -B p05_chart2_pack.py .p05-chart2/candidates/p05_chart2_left.gdg.xz .p05-chart2/candidates/chart2x50.declarations.lean.xz --test-rejections
python -B p05_chart2_pack.py .p05-chart2/candidates/p05_chart2_right.gdg.xz .p05-chart2/candidates/chart2x51.declarations.lean.xz --test-rejections
python -B p05_chart2_three.py .p05-chart2/three --packets .p05-chart2/candidates
python -B p05_chart2_dag.py .p05-chart2/three P05Chart2Three .p05-chart2/three/p05_chart2_three.gdg.xz --goals .p05-chart2/three/goals.json --arith --page 384 --batch 32 --build
```

For the independent 16-bound replay, generate its original subcube sources with `python -B p05_chart2_zeros.py 2 51 355 385 --upper` and run

```sh
python -B p05_chart2_dag.py .p05-chart2/dag16 P05Chart2Compact16 .p05-chart2/P05Cube2x51x355x385B*.lean --page 256 --batch 16 --build
```

## Whole-pair status

The independent Python verifier accepted complete blocker-free candidate upper bounds of 89 and 100, both before and after deleting redundant premises. Each minimized packet rejects a corrupted self-reference and a false terminal. **The Lean roots for 89 and 100 and their join at 378 were pending at this checkpoint.** `P05Chart2Unrestricted.lean` is the downstream source for that join. Compile it only after both generated arithmetic roots succeed.

```sh
python -B p05_chart2_whole.py
```

This runs one Lean worker, restores completed modules from a source-and-olean hash journal, and enforces a 900 MiB anonymous-memory limit. The right run had verified more than 11,000 original records at this checkpoint. The deterministic driver switches to the certified indexed lookup at logical page 12 on the right and page 4 on the left. Dense pages are split into 256-record modules with eight records per computation. Measured fragments used 403–498 MiB of private memory. The complete run requires several hours on the measured host. The quantitative root and its axiom report determine completion.

| Deterministic artifact | Records or size | SHA-256 |
|---|---:|---|
| 98-module ordered source manifest | 98 modules | `0a03ae3bd936bfe97632e10f598bbdc0f83953f755e9f09eed2f803cf75be2a8` |
| Compact 16 generated source manifest | 15 modules | `1266231edf594819825fa2cc55f7a048dcbe7ab465087e33659e6111b7124c0e` |
| Three-zero generated source manifest | 11 modules | `b82988dfd2eccd4b262c8f8493ae6741a6c71df3b371ebca67311fa9f559ec5c` |
| Three-zero `gdg.xz` | 13,836 bytes | `730b138f788b771aca86651339d1c4e85c47d0a52a857bfd23312f8d64b214f9` |
| Left expanded declarations, uncompressed | 150,814 declarations | `8c3fa23788f634cd1094af5ff93ad19d23426a0d797927e5d518c74f6e9f25f9` |
| Right expanded declarations, uncompressed | 138,782 declarations | `5ab3b03bf2d81c9e2fb98560eab076c2c232a803c52a24d819ffe8b6c94637b1` |
| Left original `gdg.xz` | 150,820 records | `71a9670db9729468b21886625a5480a5b839b6d913363ca3370a2596d0514765` |
| Right original `gdg.xz` | 138,788 records | `50d1bd21697e37a704f87c17e19ef78fdf6de289c0d69a1449e4b49694f368d9` |
| Left minimized `gdg.xz` | 92,765 records | `02b952d52b1b817b3aef106fa7e02d5ba7bf675fc67b0352334f7fdc7f8537a7` |
| Right minimized `gdg.xz` | 85,988 records | `169b66c20b4556479900369f51624531b3c72d33f2fd54858ea3e805f68b6e56` |

The compact 16 and three-zero source manifests hash the concatenation of `sha256sum` lines for their generated modules sorted by filename. The 98-module manifest uses the build order printed by its generator. A separate 17,904-byte geometric split tape for the original whole chart gives the external upper bound 378 with independent C++ and Python checks. Run `python -B p05_chart2_packet.py --test-rejections` against the committed original row packet.
