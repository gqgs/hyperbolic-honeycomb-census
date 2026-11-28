# Sharing exclusions across adjacent-cap row choices

`GroupedRowTree.bound` proves an upper bound on the number of original selectors containing a given seed. It applies to any original problem satisfying the existing `TrivialMask.Good` condition. The proof combines chart implications, compulsory row splits, and families of charts excluded by the same required options.

For an exclusion family with premise mask `m`, the certificate supplies the finite list of excluded options. For each listed option `i`, a tape of earlier valid implications proves that extending `m` by `i` leads to a contradiction. The kernel checks that the list's mask is exactly the recorded exclusion mask. At a row-tree node, only families whose premise is contained in the node may remove options. The remaining options each require a child upper proof. At a terminal, meeting every compulsory row determines at most one original labeling. This permits the same impossibility argument to discharge options at multiple nodes and in different rows.

`GroupedRowTree.exclusion_sound` reports `propext` and `Quot.sound`. `GroupedRowTree.bound` reports those axioms and `Classical.choice`. Three negative controls use the actual `(3,413)` root data. The kernel rejects a lowered total, a missing live option, and an empty contradiction tape. Each control reports only `propext`.

## Deterministic certificate inputs

The generator reads the existing SHA-pinned unblocked tree and 67,557 signed geometric clauses. It identifies Horn rules by their full premise and conclusion, retains backward references, and shares a single 53,935-rule bank across five residual chart pairs. Earlier rule dictionaries may supply a rule after checking both masks. The generator walks every omitted edge's tape backwards, retaining its necessary premises. The kernel checks every retained exclusion against the global rule bank.

| Charts | Original row nodes | Static exclusion families | Occurrences of these families in the row tree | Proposed count |
|---|---:|---:|---:|---:|
| 3, 413 | 3,012 | 5,564 | 21,649 | 368 |
| 1, 413 | 9,760 | 6,707 | 51,316 | 3,348 |
| 2, 410 | 11,654 | 9,393 | 70,588 | 4,016 |
| 3, 411 | 9,388 | 6,412 | 54,387 | 2,724 |
| 1, 411 | 35,364 | 9,484 | 136,789 | 16,096 |

The generator joins blocks of sixteen pages for the four larger fibers. The 4,934 generated sources have SHA-256 `4f2d2dc9143fb4b3f2fee9a9fd72e255500932b43cc8659a2216fd576e3a29d4` for the concatenation of their sorted `sha256sum` lines. A second generation with an empty branch cache reconstructed the entire module schedule and all 4,934 source hashes byte for byte from the compressed unblocked tree and the pinned signed input. A proposed count becomes an original upper bound when its `Upper` root has passed Lean. [Certified fiber results](p14_remaining_fibers.md)

## Replay

Use the pinned Lean 4.24.0 executable and the signed-input and legacy rule releases. Add their transitive object directories with repeated `--dependency` flags if they were built outside the local cache layout. Each kernel process has a 1,800,000 KiB resident limit by default. A receipt binds the source and transitive source fingerprints, external imported objects, compiler version and actual output object. Reusing a checked numeric block requires a matching receipt.

```sh
python -B p14_grouped_replay.py /tmp/p14-grouped --generate /tmp/marked-upper \
  --dependency /tmp/p14-four --dependency /tmp/p14-original --target P14GroupedControls
(cd /tmp/p14-grouped && sha256sum -c sources.sha256)
python -B p14_grouped_replay.py /tmp/p14-grouped --dependency /tmp/p14-four \
  --dependency /tmp/p14-original --target GroupedP14I3J413Upper --jobs 2
```

Omitting `--target` checks all five upper roots. Use a fresh output directory for a clean replay. The generator's intermediate branch descriptions and the SAT solver are outside the theorem's trust base.

All five grouped upper roots passed. The complete run comprised 4,936 source-bound receipts, including the two hand-written core modules used in their dependency closure. Their sampled worker elapsed times sum to 11,387.22 seconds, and the largest individual sample was 1,129,168 KiB RSS. The scheduler ran bounded workers concurrently. This sum includes elapsed time while workers competed for the same CPUs. [Exact original table and nine-cell join](p14_remaining_fibers.md)
