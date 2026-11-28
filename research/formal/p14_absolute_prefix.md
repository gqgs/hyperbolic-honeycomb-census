# First 1,024 learned clauses for the adjacent-cap selector

The Lean theorem `Census.P14Absolute.Prefix.selectors` says that every `ids ∈ fullSolutions p1_4` satisfies the signed clause at every zero-based absolute ID below 68,581. IDs 0 through 67,556 are the unblocked original bank. IDs 67,557 through 68,580 are the first 1,024 learned rows in the released CRUP1 stream. This theorem supplies universal implications for the adjacent-cap counting tree. An upper bound on the selector count also requires enough later implications and a checked counting tree.

The reducer uses the signed original clause at its actual absolute ID. For each cited unit, it checks that all its literals except the proposed unit already occur in the target. For the final cited clause, it checks containment in the target together with the complements of the independently forced units. Every reference must precede its target. The proof invokes `TrivialUpperTree.Flat.replay`, with no blocker or model list. The separate theorem `Census.P14Absolute.Prefix.closed` accepts the input-bank validity hypothesis for any selector problem. The marked theorem instantiates it with `Census.P14UpperChunks.original_valid`. Both root axiom reports are `propext`, `Classical.choice`, and `Quot.sound`.

The prefix uses 4,074 references, including 865 distinct original clauses and 1,006 distinct learned clauses. Its highest original ID is 66,947. The raw 21,368 bytes through its final CRUP1 record, including the magic header, have SHA-256 `13e6cbcdd2ad0201d61410d243c2c69dbca5c8e5d0a793af64cb22df7b7ec170`. An independent readback parses the balanced tables emitted in Lean syntax and checks every signed target and ordered list of absolute reference IDs against the original binary stream. The kernel verifies the inferred unit literal and conflict conditions. Python and the SHA digests establish the binding between the checked Lean literals and the private packet.

## Field widths

An independent parse of the entire pinned CRUP1 verified the following encoding limits. It counted 1,048,897 learned rows, with at most 37 references per row, a maximum signed target-literal code of 827, maximum unit reference 1,116,452 and maximum final conflict reference 1,110,839. Exactly 90 final IDs exceed the previous 20-bit field. The first occurs at learned row ID 1,057,087, with final reference 1,056,299. A 20-bit remainder would read this reference as 7,723 and its carry would alter the packed units field.

The new representation stores the final ID in a separate natural-number lookup. The unit count occupies eight bits, and each unit packs a 10-bit literal and its absolute ID in a 32-bit digit. These widths admit the observed extrema. The field scan checks structure and backward references throughout the packet. The Lean consequence established here ends at ID 68,580.

## Replay

From `formal/`, put the pinned Lean 4.24.0 `lean` executable on PATH or set `LEAN` to its absolute path. Generate the original signed packet and check its source bank once. An existing fully checked bank can be reused. The packet regeneration and original bank recipes are documented in [the whole-selector notes](trivial_search_upper.md) and [the signed-input notes](p25_original.md).

```sh
python -B generate.py
python -B trivial_search_indices.py
python -B TrivialMaskPrefixCompact.py --data-only
python -B trivial_search_upper_replay.py /tmp/marked-upper p1_4
python -B p25_original_check.py /tmp/marked-upper /tmp/p14-original --table p1_4 --build
python -B p14_absolute_prefix.py /tmp/marked-upper /tmp/p14-prefix \
  --dependency /tmp/p14-original --build --marked --profile
(cd /tmp/p14-prefix && sha256sum -c p14-absolute-prefix.sha256)
```

The prefix kernel reduction runs a single worker with a default 970,000 KiB resident limit. Add `--resume` after an interruption. If the original bank was built with prebuilt dependency directories, pass the same directories individually using `--dependency`. The pinned `p1_4.inputs.xz` and `p1_4.rup.xz` digests are in `trivial_search_upper.sha256`. The reproducible manifest of the 11 generated Lean files has SHA-256 `d3e1f5ad82a7331d77bd1c302084ffffae84782bc71444de132a24797f130c4a`.

The three hand-maintained files for this checkpoint are `P14AbsolutePrefix.lean`, `p14_absolute_prefix.py`, and these notes. Generated Lean tables and compiled objects remain in the replay directory.
