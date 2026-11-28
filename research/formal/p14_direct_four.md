# Four original adjacent-cap markings

The `p1_4` branch defined only by charts 3 and 409 contains exactly four original markings. `P14DirectFourModels.four_masks` identifies their complete option masks, including multiplicity, as a permutation of the four literals in `P14DirectFourModels.records`. Their indices in the checked positive archive are **1, 2, 45 and 46**. The checked relabeling that fixes 3 and interchanges 409 and 412 gives the same count for (3,412).

The upper proof uses no positive witness or solution-blocking assumption. It checks all 20,512 row alternatives and 34,362 propagation-tape steps in the 993-node unblocked subtree. To justify its 8,625 Horn implications, Lean compares both the premise mask and the conclusion mask against the previously checked dictionaries. The following counts are disjoint.

| Source of the implication | Count |
| --- | ---: |
| Exact match in the earlier (2,409) proof | 3,402 |
| Additional exact match in the earlier (1,409) proof | 2,940 |
| Signed source clause in the checked 49,152-clause prefix | 807 |
| Fresh polygon walk | 1,450 |
| Fresh flag collision | 18 |
| Fresh derivation from earlier checked implications | 8 |

`P14DirectLegacyFacts.valid` proves that each cited implication holds for every original marking satisfying its own premise mask. Its theorem requires no choice of either old branch. `DirectTreeReuse.rules` checks the new rule has exactly the cited premise and conclusion. This permits reuse of a local computation without assuming symmetry between unrelated branches. In a separate join, Lean checks the four literal masks against their positive witnesses and proves that their distinctness and the upper bound exhaust the branch.

For `C(i,j)` equal to the number of original marked selectors containing charts `i,j`, the unrestricted total is now exactly

```text
592 + ∑_{i∈{1,2,3}, j∈{410,411,413}} C(i,j).
```

`P14DirectFourModels.upper_of_nine` reduces the 29,160 unrestricted upper bound to those nine remaining upper bounds. The numbers concern selections in the original adjacent-two-cap table before quotienting. The nine bounds are still open. `P14NineBounds.upper_iff_nine` proves that they are jointly necessary and sufficient for this raw upper bound. Lean counts the distinct certified positive columns in each of the nine fibers. Since their lower bounds already exhaust the budget of 29,160 after adding 592, an excess in any one fiber forces a strict excess in the whole table. The two new declarations, `lower` and `upper_iff_nine`, have only the three standard axioms listed below.

## Replay

From `formal/` under pinned Lean 4.24.0, supply the checked objects for the earlier adjacent-cap branches, the 49,152-clause source prefix, and their transitive dependencies. Add further `--dependency` arguments for split caches. The runner uses one guarded worker at a time with a 970,000 KiB limit and regenerates its tables from the existing compressed original tree. It requires no new binary proof packet.

~~~sh
lake env python -B p14_direct_four.py --work /tmp/p14-four \
  --dependency /tmp/p14-two409 --dependency /tmp/p14-column --dependency /tmp/p14-pair \
  --dependency /tmp/p14-direct --dependency /tmp/p14-original \
  --dependency /tmp/p14-root-zero --dependency /tmp/dead-options \
  --dependency /tmp/coxeter-positive/kernel --dependency /tmp/coxeter-physical \
  --dependency /tmp/p14-direct-chart342 --original-packet /tmp/marked-upper --resume
~~~

After the complete run, `lake env lean P14NineBounds.lean` checks the reverse implication. Include the checked four-record object directory and its dependencies in `LEAN_PATH` as in the preceding command. On the measured host this additional proof took 6.4 seconds and peaked at 1,355,660 KiB RSS.

Use `--upper-only` to verify the unblocked upper without the four-record identification. A complete run screens the generated proofs and audits all eight transitive axiom lists.

The 156-entry `p14-four-sources.sha256` has SHA-256 `b28225aeed18a188c0b243bac72412120da1358edf65c5b748959bfe3a4c75bb`. The audited declarations use only `propext`, `Classical.choice` and `Quot.sound`.
