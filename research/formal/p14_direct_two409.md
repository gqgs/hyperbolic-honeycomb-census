# Exact support of the first and last adjacent-cap selector rows

No original marked selector in `p1_4` contains both charts 2 and 409. The same holds for charts 2 and 412 by the checked flag relabeling that fixes chart 2 and swaps 409 with 412. The counts are before any quotient of markings. The source table enumerates the adjacent-two-cap link using the trivial subgroup of its flag symmetries.

Together with the earlier chart-0 and chart-408 exclusions, these results settle which of the 24 pairs from the first and last compulsory rows occur. The entries below are indices into the separately certified positive table. A dash denotes a proved empty fiber.

| First chart | 408 | 409 | 410 | 411 | 412 | 413 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | — | — | — | — | — | — |
| 1 | — | 0 | 424 | 5,816 | 25,132 | 25,428 |
| 2 | — | — | 296 | 6,160 | — | 25,716 |
| 3 | — | 1 | 617 | 5,819 | 25,145 | 25,708 |

`P14DirectTwo409.actual_rows` checks that these are rows 0 and 29 of the original selector, and `matrix_support` proves the existence or exclusion of a complete original marking for every entry. The same result is expressed using branch counts by `count_support`. The entry “0” for (1,409) is an actual witness index.

The 985-node subtree of the blocker-free row proof checks all 23,956 alternatives and 40,297 implication-tape steps. There are 10,127 distinct implications. Of these, 5,146 are certified by literal inclusion from the first 32,768 independently validated original geometric clauses. The remaining 4,981 are checked using flag collisions, required polygon walks or earlier implications. The upper reads no positive selector list. The Lean proof of exact support uses only the 13 addressed previously verified positive witnesses.

If `C(i,j)` counts the original markings containing both charts, the unrestricted length is now exactly

```text
584 + ∑_{i∈{1,2,3}, j∈{410,411,413}} C(i,j) + 2 C(3,409).
```

`P14DirectTwo409.upper_of_ten` reduces the unrestricted upper of 29,160 to the nine positive matrix upper bounds and the separate bound `C(3,409) ≤ 4`. This checkpoint establishes the entire zero pattern. Those ten upper bounds remain open here.

## Replay

From `formal/`, use Lean 4.24.0 and the object directories built by the earlier pair and column checkpoints. The source bank, chart-0 proof and accepted positive family are transitive dependencies. Add further `--dependency` entries when those releases use split caches.

~~~sh
lake env python -B p14_direct_two409_release.py --work /tmp/p14-two409 \
  --dependency /tmp/p14-column --dependency /tmp/p14-pair \
  --dependency /tmp/p14-direct --dependency /tmp/p14-original \
  --dependency /tmp/p14-root-zero --dependency /tmp/dead-options \
  --dependency /tmp/coxeter-positive/kernel --dependency /tmp/coxeter-physical \
  --dependency /tmp/p14-direct-chart342 --original-packet /tmp/marked-upper --resume
~~~

The release regenerates its untrusted row tapes from the existing compressed full row tree, checks each numeric shard in the kernel with a 970,000 KiB worker budget, and audits the eight terminal axiom reports. No new binary certificate is needed.

The 170-entry `p14-two409-sources.sha256` manifest has SHA-256 `3c1909296580a84276b269c9fa0fb7d2ac54a0f32e3e247c303f56b75a8b5917`. The literal-row identity has an empty transitive axiom list. All other audited roots use only `propext`, `Classical.choice` and `Quot.sound`.
