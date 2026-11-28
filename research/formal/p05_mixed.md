# The one-cap mixed central fiber

Exactly **13,840** entries of `fullSolutions p0_5` contain the six original chart IDs `[1,347,351,49,95,389]`, counted with their original multiplicities. The pinned Lean kernel checked `Census.P05Mixed.originalUpper` and `Census.P05Mixed.exact_count`. The latter pairs the new upper bound with the independently certified `P05CentralBounds.central_lower`. [Exact statement](P05MixedExact.lean)

## Why the symmetry cuts preserve the count

Let a missing marking be an actual original solution containing the seed and containing none of the 13,840 proposed keys as a subset. Two original chart relabelings carry accepted selectors to accepted selectors. For both generators, each of the 13,840 target keys is supplied with an in-range preimage key. Lean checks equality between the relabeled preimage mask and the literal target mask, and checks the same equality for the seed. A missing marking therefore stays missing after every generator and every word in the generators. The proof uses all keys here, including the keys whose individual negative clauses were omitted from the refutation. [Generator images](P05MixedImages.lean) · [Closure and word induction](P05MixedOrbit.lean)

Among missing markings choose one maximizing the ordered pair of selected chart IDs in compulsory rows 7 and 1, in that order. Each row has exactly one selected chart in an actual solution. The bounded score is `1024 * first + second`, and both chart IDs are below 528. A proposed cut is valid only if its supplied word carries the specified selected choices to a strictly larger pair. This proves each canonical signed clause for that single maximal counterexample, including the cuts that use a tie in the first row. Ties between whole maximizers require no choice of a unique representative. [Maximality and both cut cases](P05MixedOrbit.lean)

The standalone theorem `Census.P05Mixed.missing_preserved` exposes the full-key result directly. It transports all 528 option bits under every supplied generator word. Its proof requires the physical charts and the complete preimage table. [Full-key transport theorem](P05MixedClosureWitness.lean)

The input dictionary includes 24 compulsory-row clauses, 4,407 overlap clauses, 14,676 original polygon clauses, and 1,501 canonical cuts. Forty-five forced literals yield a smaller signed instance. The 23,595 sufficient input clauses in this instance comprise 24 rows, 4,389 overlaps, 14,655 polygon clauses, 1,501 cuts and 3,026 individual key blockers. Each blocker is justified by the missing-marking hypothesis. The cofactors are validated by signed-set inclusion in a falsified-literal mask. The 21,045 learned clauses use 629,480 counted antecedents and end in the empty clause. Short propagation segments can discard false literals that no later antecedent requires. The checker proves this operation preserves the contradiction. [Signed propagation](P05MixedChunks.lean) · [Geometric interpretation and counting reduction](p05_mixed_semantics.py)

A contradiction excludes any missing marking. Lean checks that each proposed key meets every compulsory row. For an actual marking, containing such a key forces equality of the two masks. The existing original-selector multiplicity theorem then yields `count p0_5 (mask seeds) ≤ 13840`. Taking the number of canonical survivors times a group order would give a different and insufficient bound. [Original multiplicity theorem](FiberComplement.lean) · [Independent positive branch count](P05CentralLower.lean)

## Replay

Use pinned Lean 4.24.0 and the Python research sources. Run in `formal/` with the original `Tables.lean` available. The project's standard `python -B generate.py` command regenerates that table when required. A dedicated output directory keeps generated Lean sources and objects together.

```sh
python -B p05_mixed_release.py /tmp/one-cap-mixed --resume
```

The default path builds the private dependency sources under the chosen directory. It uses one kernel worker and an RSS limit of 1,200,000 KiB. Set `LEAN` to the pinned compiler path if it is outside the project's standard toolchain directory. The optional repeatable `--dependency DIR` reuses previously checked objects. The `--exact` join additionally needs the existing `P05CentralLower` release and its transitive dependencies. The upper-bound replay is independent of that positive release.

```sh
python -B p05_mixed_release.py /tmp/one-cap-mixed --emit-only
python -B p05_mixed_release.py /tmp/one-cap-mixed --phase join --resume --exact \
  --dependency /path/to/positive-branch-objects
```

The pinned packet `p05_mixed_13840.xz` has 1,372,272 bytes and SHA256 `f33b36d6c5c95950328a16176299264bb8536c33a3cef606e60ed97d64bc6cef`. Emission produces `mixed-release.sha256`, whose 935 entries cover the generated propositions, their private Lean source dependencies and the mixed-certificate scripts and packet. Its SHA256 is `8c7f36066c06e97517b6933873ab9e64cf45011104d7a8a583e90f1e7c4136da`. The pinned kernel checks the concrete original clauses, physical chart transports, preimage identities and every used propagation segment. Python and CaDiCaL propose data. Their SAT answers are dispensable for replay.

A second reader represents clauses and false literals as sets. It independently walks the original polygon data, evaluates both sorts of maximum cuts and replays every antecedent. The short propagation certificate has 133,434 segments, at most five unit events per segment. The optional full-key transport theorem can be checked separately after a cold build with the project kernel.

```sh
python -B p05_mixed_set_audit.py
LEAN_PATH=/tmp/one-cap-mixed /path/to/pinned/lean P05MixedClosureWitness.lean
```

To regenerate the packet itself with the exact original tables and accepted-mask proposal, use the pinned CaDiCaL shipped beside Lean.

```sh
python -B p05_mixed_core.py .trivial-search .trivial-search/p0_5.masks \
  /tmp/one-cap-mixed-solver /tmp/one-cap-mixed-rebuilt.xz
cmp p05_mixed_13840.xz /tmp/one-cap-mixed-rebuilt.xz
```

## Verification receipt

The kernel reported `[propext, Classical.choice, Quot.sound]` for `Census.P05Mixed.checkedClosure`, `missing_preserved`, `contradiction`, `originalUpper` and `exact_count`. Every numerical page passed `decide +kernel`. The observed resident peaks were 819,012 KiB for the largest retained numerical page, 767,836 KiB for the contradiction, 759,284 KiB for the upper bound and 804,976 KiB for the exact count. The retained 815 mixed-certificate objects total 292,225,856 bytes, in addition to the prerequisite release objects. A clean emission reproduced the source manifest and matched the 810 generated check sources and 118 bootstrap sources from the checked run. The build reused checked prerequisite objects. The independently executed set reader returned 13,840 keys, 20,608 facts, 23,595 inputs, 21,045 learned clauses and 629,480 antecedents.
