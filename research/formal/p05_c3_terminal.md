# The original chart-3 complement

Lean proved that at most 3,096 original ordered selectors in the one-cap trivial-stabilizer table `p0_5` contain option 3. The independently checked positive lower bound is 3,096, so the count on this original branch is exactly 3,096. The upper theorem is `Census.P05C3Rup.Word.Terminal.upper : TrivialMask.count p0_5 (TrivialMask.mask [3]) ≤ 3096` in namespace `Census`. The lower theorem is `Census.P05Relabel.branch3`; its singleton mask `2^3` equals `TrivialMask.mask [3]`. The standalone integer verifier also checked the complete upper certificate and can replay both earlier unblocked geometric DAGs. [Positive lower bound](P05RootBranches.lean)

The terminal contains 28 original mandatory row clauses, 4,922 domain clashes, and 52,708 original polygon clauses. An additional 11,852 left and 3,402 right premises refer to zero-count records in the two earlier chart-2 geometric DAGs. The 3,096 distinct blocking masks each meet every compulsory row. Exact row selection implies that any true completion containing such a mask is equal to it. This argument preserves the multiplicity of the original ordered selector by the previously proved `FiberComplement.bound`. No candidate needs to be assumed accepted for this upper implication.

The terminal concludes the single negative literal for original option 3 after 178,293 RUP deductions with 3,015,490 antecedents. Each propagation checks the surviving literal directly against the earlier integer clause and the assumed false literals. To construct the certificate, two successive restrictions by fixed literals and conditional failed-literal tests shortened the raw subproblems. The reconstruction justifies each restriction against its original premises. The 121 frontier cases, the second 100-member branch, and the remaining elementary exclusions are joined by the original rows 15, 12, 4 and 2. Ordinary RUP into the common word bank allows different branches to reuse a reason. The checked root has no dependency on the frontier's wide-transport theorem.

The kernel verified every one of the 929 deduction pages, 396 original-clause pages and 25 blocking-mask pages. It joined all 254,301 clause records and reported only `propext`, `Classical.choice` and `Quot.sound` for the original upper theorem. The final generated source has SHA-256 `334796560cfcccdec62e0cb84fcb07fdfddbd10d4950c5355a4fcc73a051f2cf`.

The terminal packet `p05_c3_terminal.c3w.xz` is 7,139,992 bytes. Its SHA-256 is `d73c59ea2d2b4f51ec64b0a17e8520dd2037bce3ca521901148d57fec990e229`. Reproduce the independent full integer replay from `formal/` after staging the minimized chart-2 DAGs described in [the chart-2 checkpoint](p05_chart2_completed.md).

```sh
python -B p05_c3_replay_word.py p05_c3_terminal.c3w.xz \
  .p05-chart2/candidates/p05_chart2_left_short.gdg.xz \
  .p05-chart2/candidates/p05_chart2_right_short.gdg.xz --recheck-bank-dags
```

The six-cell sparse packet is `p05_c3_six.json.xz`, SHA-256 `d3025bf1511f9efd7d61535c62375ac0de1ccd07165bb3f49bdea2eb26ea9fc7`. Its original seeds are [352,323,95,49,3], [364,323,95,49,3], [71,97,49,3], [273,97,49,3], [352,323,97,49,3] and [364,323,97,49,3]. The first of these also has the self-contained `P05C3Pilot.lean` certificate. The four-completion packet is `p05_c3_four.json.xz`, SHA-256 `077ea4f59b88097825357a977fbf68edf421f698e29901716a385f23261590c3`. Lean proved `Census.P05C3Rup.exact245x97x49x3` using the checked upper and the previously accepted positive columns. Each compiled concrete theorem prints only `propext`, `Classical.choice` and `Quot.sound`.

```sh
python -B p05_c3_pilot_replay.py
python -B p05_c3_bootstrap.py
python -B p05_c3_rup.py emit p05_c3_six.json.xz .p05-c3-six P05C3Six --build
python -B p05_c3_four_replay.py
```

For the complete terminal, choose a scratch directory with room for the generated Lean files and objects. The two middle commands can run concurrently. Each may also take a disjoint, zero-based, half-open interval `--start A --stop B` of its page list. The final command verifies any outstanding prerequisites and joins the kernel declarations. Receipts include digests of generated sources and their generated parents. The pinned toolchain is Lean 4.24.0.

```sh
python -B p05_c3_bootstrap.py
python -B p05_c3_terminal.py p05_c3_terminal.c3w.xz --generate
python -B p05_c3_terminal.py p05_c3_terminal.c3w.xz --phase geometry
python -B p05_c3_terminal.py p05_c3_terminal.c3w.xz --phase arithmetic
python -B p05_c3_terminal.py p05_c3_terminal.c3w.xz --phase terminal
```

The default replay workspace is `/tmp/p05-c3-terminal`; pass `--out` consistently to change it. Replaying a packet requires neither a SAT solver nor a source list of accepted masks. `p05_c3_cadical.py`, `p05_c3_cofactor.cpp`, `p05_c3_cofactor.py`, `p05_c3_minrup.py` and `p05_c3_join.py` document the separate, untrusted construction path.


For the canonical construction, `p05_c3_rebuild.py OUTPUT` uses the original option-only geometric CNF, the two chart-2 DAGs and the independently recorded candidate masks. The optional `--work` selects temporary storage. It compiles the failed-literal extractor and calls the pinned CaDiCaL 2.1.2 binary. The original solver executable has SHA-256 `48bbd538966156dedba887201e656549152a9eaf6ac5a72e00d47f26fcf3c846`. The ordering of the 129 independently proposed conditional proofs is explicit in `p05_c3_order.txt`. The integer replay may optionally use `--compare-masks .trivial-search/p0_5.masks` to check equality of the 3,096 candidate masks with the existing positive archive on chart 3.

The live kernel replay uses the common, definitionally equivalent `P05FastPaths.quick_eq` interpreter beginning at original clause 1,536. To reproduce that variant, add `--fast-from 1536` to the generation command and pass `--fast-library DIR` to each replay phase, with `DIR` containing the checked `P05FastPaths` and `P05FastGeometry` modules. It has the same terminal words, original source predicates and arithmetic obligations as the baseline replay.

The file `p05_c3_rebuild.py` provides a cold construction command using `p05_c3_order.txt`. The individual per-fiber solver passes and the independent complete integer verification have run. A fresh cold construction reached the original frontier solvers and was paused to reserve memory for the combined geometric imports. The checked terminal replay used the supplied packet. [Original-check optimization and controlled replay](p05_fast_paths.md)


## Unconditional Lean receipt

The final replay completed on 28 November 2026. Its fully qualified statement is

```lean
Census.P05C3Rup.Word.Terminal.upper :
  Census.TrivialMask.count Census.p0_5 (Census.TrivialMask.mask [3]) ≤ 3096
```

The actual terminal log ends with

```text
'Census.P05C3Rup.Word.Terminal.upper' depends on axioms: [propext, Classical.choice, Quot.sound]
checked P05C3Terminal 4.51
```

The pinned Lean 4.24.0 run placed the entry module in `/tmp/p05-c3-terminal` and wrote the build log to `.p05-c3-rup/terminal-final.log`. The generated `P05C3Terminal.lean` has SHA-256 `334796560cfcccdec62e0cb84fcb07fdfddbd10d4950c5355a4fcc73a051f2cf`. The resulting `P05C3Terminal.olean` is 61,960 bytes with SHA-256 `0ee52a0b949ece661d01cc5e06f0b50d86d332dd21026baf44413a426591c8c3`. The driver's recursive source receipt is `f855f814f490b73a74187d3d2ea1ed897eb95dfdfb06f08e7e56f15a981befb3`.

Each compiler invocation used one Lean worker, a 630 MiB Lean allocator limit and a 49,152 KiB stack setting. The full generated scratch directory occupied 885 MiB after completion, including sources, compiled objects and receipts. The 4.51 seconds reported for the terminal module cover the final join after its dependencies were ready. The optional cold certificate construction had stopped at a source-fiber boundary with 5.9 MiB in its dedicated working directory when the aggregate imports began.
