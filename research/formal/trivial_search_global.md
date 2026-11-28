# Absolute-dictionary bounds for original p2_5 selectors

Five checked consequences concern the original list `fullSolutions p2_5`. Chart numbers are zero-based. With `count` and `mask` from `Census.TrivialMask`, each path specifies all options required of the selector.

| Required chart options | Proved count | Lean theorem |
| --- | --- | --- |
| 258 | 0 | `Census.TrivialForest.P25.count258` |
| 164, 14, 80, 333, 142, 117, 125, 89, 266, 253, 1, 365, 269, 259 | ≤ 1 | `Census.TrivialForest.P25.unconditional_leaf25024` |
| 41, 303, 266, 251, 1, 365, 269, 259 | ≤ 4 | `Census.TrivialForest.P25.unconditional_node11` |
| 73, 267, 252, 1, 365, 269, 259 | ≤ 32 | `Census.TrivialForest.P25Canonical23990K8.unconditional` |
| 343, 329, 105, 73, 266, 252, 1, 365, 269, 259 | ≤ 80 | `Census.TrivialForest.P25Canonical51844K8Slim.unconditional150` |

These theorems have no clause-validity or certificate hypotheses. All five print only `propext`, `Classical.choice`, and `Quot.sound`. The results are upper bounds for fixed residuals, except for the proved zero count. The whole numerical bound under its explicit signed-clause hypothesis is documented in `trivial_search_forest.md`.

## How the bounds are connected

The proof of all 54,960 original geometric clauses comes from `Census.P25UpperChunks.original_valid` in `P25UpperOriginal`. Page P0012 supplies all canonical RUP consequences needed by the four-leaf subtree. For the 32-leaf branch, two checked modules cover 46 actual nodes at page P0072. The 80-leaf result uses 123 nodes of the complete-root plan and the P0078 typed consequence. It reuses the same signed subtree certificate that the complete-root calculation consumes.

The canonical signed dictionary has 859,057 entries. Numerical modules import a compact copy of its 786 integer pages. Every local number is checked by Lean definitional equality to the original. Routing equalities connect the pages. `Census.TrivialForest.RawSlim.Eq.code_eq` equates the two final code lookups for **all** natural numbers. Its printed axiom list is `[propext]`. The compact page objects occupied about 136 MiB in the measured build, and the original page objects occupied about 343 MiB.

A separate theorem verifies that every one of the 745,920 possible descriptor slots among nodes 0 through 24,863 refers to a clause below 135,856. Each of 3,108 kernel computations checks 240 interleaved words. Bits 24 and 25 of a word vanish. When bit 23 is set, bits 18 through 22 vanish. This bounds the high eight bits of the 20-bit reference field by 32. The proof connects those bits to the actual `P25.word` lookup. `IdRange.bound` uses the node indices of the actual subtree and the lengths of the original rows to bound every inspected source ID. `RawSlim.prefix_mask` connects the complete numerical lookup to the shorter canonical P0078 dictionary on that interval.

## Reproduce the checked sample

Use the pinned Lean 4.24.0 Linux binary and Python 3.10 or later. Start in `formal` with the numerical forest and the existing RUP and geometric-input dependencies built. The first directory below is the output of `trivial_search_forest.py emit`. The second contains the canonical sources `P25SharedP0000Data.lean` through `P25SharedP0785Data.lean` produced by `bit_rup_shared.py`.

```sh
sha256sum -c trivial_search_global.sha256
python trivial_search_global_release.py prepare "$FOREST_SOURCES" "$SHARED_BANK_SOURCES" .global-scope
python trivial_search_global_release.py verify "$LEAN" .global-scope --stage sample
```

Supply the prebuilt directories through `LEAN_PATH` or repeated `--prebuilt DIR`. The required public modules include `P25ForestUpper`, `trivial_search_forest_align`, `P25UpperOriginal`, `P25SharedP0002Result`, `P25SharedP0012Result`, `P25TermsP0072Result`, `P25TermsP0078Result`, and the canonical signed data pages, together with their existing transitive imports. The sample plan has 123 data and numerical modules followed by three final linking modules. The generator was checked against the exact sources used in verification, including all 1,132 full-forest region modules. Build objects and individual source/import SHA-256 receipts are written under `.global-scope/olean`. The replay uses the stored arithmetic certificate, Python, and Lean.

The measured final 32- and 80-branch links used 1,744,228 and 1,780,092 KiB resident memory, respectively. Peak anonymous memory was approximately 104,000 KiB for each. The driver checks numerical regions at a one-GiB ceiling and performs the final symbolic links singly at a two-GiB ceiling. Its host-memory floor is 700 MiB. The two-region-worker option is `--jobs 2`.

## Larger replay

The same prepared directory also contains the full-root source plan. Its 9,056 region proofs occupy 1,132 Lean modules. An earlier checked branch enters as a graft carrying its precise ancestor path. The region theorem checks new signed clauses once and consumes proofs of the grafts. The result for the complete root will be conditional on universal validity of its canonical RUP dictionary until that theorem is supplied separately.

The `target` stage runs the shared region plan through module 590 and then attempts the original-selector bound of 16,880 under options 252, 1, 365, 269, 259. The `full` stage continues through module 1,131. Repeated runs verify the receipts and use existing outputs.

```sh
python trivial_search_global_release.py verify "$LEAN" .global-scope --stage target --jobs 2
python trivial_search_global_release.py verify "$LEAN" .global-scope --stage full --jobs 2
```

At the five-result checkpoint, the 16,880 target and the full absolute-dictionary arithmetic replay were still running or pending. A proof source or generated module list alone does not establish either theorem.
