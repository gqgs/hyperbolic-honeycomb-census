# Interpreting the four-crossing packet on actual flags

The 15 archived subgroup tables have 2,289 local flag states. A common list of 21 words in ranks 1, 2 and 3, of maximum length 17, distinguishes the 217 proposed local types. The table certificates recompute the type of every flag from its literal rank maps and its original metric state type. They also identify which of the five link cases contains that type.

For a flag, read the metric state type after each test word, view the 21 digits as a base-eight integer, and decode the integer with a single dictionary shared by all tables. Any two flags agreeing on every positive-rank word agree on all 21 digits and receive the same color. Full rooted flag-language equivalence implies this positive-rank agreement. The ambient lower bound uses only this implication. The theorem `Census.ArchiveAnchorStatic.Lexicon.compatible` therefore applies across different subgroup tables and different endpoint choices.

For each subgroup table, `Checked` verifies four pieces of information directly.

- The numbered anchors enumerate exactly the physical flags of the selected intrinsic type.
- Each common probe word reaches its stored site before the rank-zero crossing.
- At every possible destination flag, the stored field divided by eight equals the actual local type. Its remainder modulo eight identifies the precise anchor reached after the return word for that type.
- A nonzero intersection of a selector mask with a support box supplies an installed chart whose original table entry contains the probe site and sends it to that field. The original assembly and its checked clean-lane property identify the selected chart's lane with the actual endpoint lane.

The packet contains 7,142 nonempty support entries. In these data each is a single chart bit. Each proof checks the displayed bit mask and its chart against the literal table. Binary branching mirrors the exact packet lookup, so the assertion covers arbitrary query values, including values absent from the table. Only this direction of the dictionary is needed for the numeric ledger's permitted-field theorem.

The generic theorem `Census.ArchiveAnchorStatic.coordinates` produces `ArchiveAnchorBridge.Coordinates` for any accepted, assembled endpoint with the indicated selector mask and permitted reading. For all 15 tables the generated module `ArchiveAnchorStaticNamed` exports `Census.ArchiveAnchorStatic.Certificate.table`. This selects the frame for an original table tag, proves the number of probes depends only on the link case, and identifies that case intrinsically at every local flag. The measured keys, archive indices, geometric realization, and comparison of minima have separate proofs.

## Reproduce

From `formal/`, use Lean 4.24.0, the original archive-positive and geometry builds, and the layout modules of the matching anchor arithmetic release. The semantic imports are `ArchiveAnchorBridge`, `ArchiveAnchorLedgerFacts` and `ArchiveEdgeLane`. The named export also imports `ArchiveNamedRealizations` and `AnchorPacketLookup`. The three large table proofs reuse the checked `cleanOptions` declarations in `trivial_search_p0_5`, `trivial_search_p1_4`, and `trivial_search_p2_5`. The corresponding build directories are configurable with `--dependency`; the supplied workspace defaults include the pinned mathlib paths.

```sh
python -B archive_anchor_support.py --output .archive-edge/anchor-support.json.xz
python -B archive_anchor_static.py --run
(cd .anchor-static && sha256sum -c ../archive_anchor_static_modules.sha256)
```

The arithmetic packet's uncompressed JSON has SHA-256 `882eb0d06d0717636eb2c5af9e96d7c7114ce9487bdc5432cb4aef2b87d21096`. For a quick pilot, append `--table p5_0` to the second command. Use `--resume` to keep already checked modules during a serial rebuild. The proof code does not invoke `native_decide` or declare axioms. Each concrete table theorem and the named theorem print their axiom dependencies.
