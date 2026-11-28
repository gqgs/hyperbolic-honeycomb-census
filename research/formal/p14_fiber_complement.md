# The 1,128 original adjacent-cap markings containing charts 1 and 410

The branch counts all original `p1_4` selectors containing charts 1 and 410. The upper proof reconstructs a finite covering list by refuting its complement. It uses each candidate as a proposed list of charts. A separate Lean check shows that each list meets all 30 compulsory rows. An original marking extending such a list must equal its option mask, since the original marking selects exactly one chart in every compulsory row and every selected chart occurs in some row. At most 1,128 original markings can therefore occur if the joint complement of the candidates is impossible. This argument allows repeated or unrealizable candidates. It preserves multiplicity in the original selector through the checked injectivity of the option-mask map.

`Census.FiberComplement.bound` proves this general counting argument for every original selector satisfying `TrivialMask.Good`. `Census.P14Complement1410.originalUpper` applies it to the two-chart fiber. `Census.P14Fiber1410.exact_count` combines that upper bound with the existing independent positive lower bound from `P14NineBounds.lower` to give `P14DirectSlices.cell 1 410 = 1128`.

## What Lean checks

For an original marking in the fiber, the two seed units and eight cited original clauses force ten signed literals. The checker certifies these in order. It removes falsified literals from subsequent clauses only after proving their joint falsity for every marking in the fiber.

The remaining input consists of 17,114 citations of the original signed clause bank, 425 additional geometric chart clashes, and 1,128 all-negative clauses expressing the hypothetical exclusion of every proposed candidate. The checker tests the clashes against the original flag table and compares each reduced clause to its corresponding full geometric or candidate clause, allowing only deletion of previously falsified literals. The inference that a candidate occurs is a proof by contradiction. The candidate-exclusion clauses have no unconditional geometric status.

The packet contains 10,645 reverse-unit-propagation consequences with 445,831 strictly backward unit or final references. Each step is checked on signed bit masks by Lean's kernel. The last step derives the empty clause. The solver, candidate generator and proof trimmer supply finite data. The proof of the upper bound uses no prior acceptance test for any candidate and no premise asserting that the candidate list is complete. The equality theorem imports the previously checked lower bound. These counts apply to one marked-selector fiber before any symmetry quotient.

## Replay

Use the project's Lean 4.24.0 distribution. Set `LEAN` to the absolute path of its executable. The upper needs the complete 67,557-clause `P14UpperOriginal` object and the original selector arithmetic objects, including `trivial_search_flat`, `DirectTreeUpper`, `trivial_search_p1_4` and their transitive imports. Each supplied directory may be reused across runs. The optional equality join also needs the existing `P14NineBounds` proof and its dependencies.

```sh
python -B p14_fiber_replay.py /tmp/p14-fiber-1410 --run \
  --dependency /tmp/p14-original --dependency /tmp/selector-objects \
  --dependency /tmp/p14-direct
python -B p14_fiber_replay.py /tmp/p14-fiber-1410 --run --resume --exact \
  --dependency /tmp/p14-original --dependency /tmp/selector-objects \
  --dependency /tmp/p14-direct --dependency /tmp/p14-nine-bounds
(cd /tmp/p14-fiber-1410 && sha256sum -c fiber-complement-sources.sha256)
```

Use repeated `--dependency` arguments if the prerequisite objects occupy split directories. The runner starts a single Lean kernel process at a time, with a default numeric guard of 970,000 KiB. The optional terminal join defaults to a 1,850,000 KiB guard. The measured run took 948.2 seconds from its first signed-mask object through the empty-clause proof. The full work directory occupies 75,182,837 bytes. The terminal equality recheck took 23.354 seconds and peaked at 754,120 KiB RSS. The upper and equality roots printed only `propext`, `Classical.choice` and `Quot.sound`. Two checks reject a candidate missing its first-row chart and a final conflict citing itself. Use `--resume` after interruption. The [signed bank](p25_original.md) and [previous nine-bound reduction](p14_direct_four.md) have separate reproduction instructions.

The packet `p14_fiber_1410.json.xz` is 820,764 bytes and has SHA-256 `bc36e419322b9df5d108f15167e9ae0506eb00de3cc77c0a4c38e6c94efd6b63`. The full replay emits 248 Lean modules. The GNU SHA-256 manifest of their source bytes has digest `9f0557d206f41763ec4f39e3587a38a641dfefb42344ffa4e94ca6134efc849d`.

To regenerate the packet itself, provide the original compact geometry directory, the pinned upper packet with `p1_4.inputs.xz`, and the sorted raw masks of the positive release. The compact directory needs `p1_4.compact.cnf`, its matching `.facts`, and `p1_4.dead.cnf`. The generator uses the geometric row and clash lines and discards existing blockers and the dead-option goal. Its three solver passes use the CaDiCaL binary bundled with the pinned Lean release. It removes irrelevant propagation steps and target literals by backwards tracing from each conflict, and trims the graph between passes. A clean regeneration reproduced the pinned bytes.

```sh
python -B p14_fiber_core.py /tmp/geometry /tmp/marked-upper /tmp/raw/p1_4.masks \
  /tmp/fiber-solver /tmp/fiber-rebuilt.xz
cmp p14_fiber_1410.json.xz /tmp/fiber-rebuilt.xz
```

The same generator accepts other original `p1_4` seeds with `--charts`; the numerical verifier accepts independently generated proposals with `--packet` and `--sha256`. The tested concrete result in this package covers charts 1 and 410.

## Cost of a whole-table replay

As a separate timing measurement, the bundled CaDiCaL returned UNSAT on the original released `p1_4.compact.cnf` in 5.893 seconds. Its untrimmed uncompressed LRAT trace contained 134,510 additions and 7,074,963 signed antecedent references in 56,475,847 bytes. This measures proof generation for the complete compact formula, including its candidate blockers. A geometric conclusion for the full table would also require certified bindings for those blockers and geometric inputs, and a kernel replay of the learned implications. The concrete Lean proof here uses the smaller fiber packet.
