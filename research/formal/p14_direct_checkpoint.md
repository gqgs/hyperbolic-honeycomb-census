# Direct upper certificates for adjacent two-cap markings

For the original `p1_4` selector table, Lean proves that exactly **99** raw selections contain chart 234, with no other chart prescribed. Exactly **64** selections contain the three charts 3, 411 and 275. The checked 27 selections on chart 342 and the 99 on chart 234 occupy disjoint options of the same mandatory row. Consequently the length of `fullSolutions p1_4` equals 126 plus the sum of 34 remaining, singly conditioned counts. These counts concern original marked selectors before quotienting by equivalences.

## The upper proof

The 22,732-byte compressed row packet has SHA-256 `014b6665a5e939a494be0fac01fca2334fa69fa738918d4c50572036fb0cf720`. It starts with an empty mask. A node proposes a mandatory row and the bitmap of live children. The verifier checks every original option in that row. To omit a child, the propagation tape must reach a contradiction using original chart overlap, a polygon of the prescribed order, or an already justified implication. A retained child must point backwards in the proof table to the mask reached by its tape. Its weight contributes to the parent sum.

A terminal only requires the selected charts to meet all 30 original rows. The terminal theorem uses the original selector partition and shows that at most one selector can extend this mask. This avoids rechecking the positive witness at any of the leaves.

| Original required charts | Checked nodes | Alternatives checked | Distinct geometric rules | Upper bound |
| --- | ---: | ---: | ---: | ---: |
| 3, 411, 275 | 363 | 9,216 | 4,717 | 64 |
| 234 | 456 | 11,216 | 3,878 | 99 |

For chart 234 the runner restricts the published tree and obtains 99 terminals. A fresh compulsory-row order on the same one-chart seed yields the smaller 456-node proof. Both searches use the original table and contain no positive witness blockers. The kernel validates that entire smaller upper tree from the single chart. For the three-chart result it validates the original packet slice directly. The matching lower bounds are bit-plane restrictions of the already accepted 29,160 distinct original selectors.

`P14DirectQuantities.chart234` and `P14DirectQuantities.subtree64` are the exact equalities. `P14DirectQuantities.full_after_two` is the equality for the unrestricted length. `P14DirectControls` checks that changing the root weight, deleting a root alternative or treating the empty mask as a determined terminal is rejected.

## The remaining complete upper proof

The original zero result for chart 0 leaves the first-row choices 1, 2 and 3. All three corresponding nodes of the published tree split on choices 408 through 413. The following terminal counts come from the published hint tree. `P14DirectSlices.original` proves the unrestricted length is exactly the sum of those eighteen *actual* two-chart counts. `upper_of_children` proves that matching the displayed upper bounds suffices for an unrestricted upper bound of 29,160.

| First chart | 408 | 409 | 410 | 411 | 412 | 413 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 0 | 292 | 1,128 | 16,096 | 292 | 3,348 |
| 2 | 0 | 0 | 4,016 | 496 | 0 | 16 |
| 3 | 0 | 4 | 376 | 2,724 | 4 | 368 |

Each cell has a direct replay address, for example `--path 1 409`. Its 1,667-node proof proposal is 2,670,943 bytes of generated Lean source. It checks 33,376 alternatives. Numeric dictionaries use packed pages and split large fields across compilation units. The optional `--original-packet … --original-prefix 16384` mode reuses previously checked original clauses. It verifies that each cited signed clause implies the specified Horn rule and retains the independent direct checker for the others. For cell (1,409), 3,735 of 10,292 rules match the original prefix and 6,419 match the complete original dictionary. The optional nine-node pilot with mass four checks this bridge against 220 clause citations from the certified prefix. The larger (1,409) proof has been generated and measured. Its kernel replay and the complete eighteen-child upper remain open in this checkpoint.

## Reproduce

Use the project's pinned Lean 4.24.0, Python 3 and a C++17 compiler from `formal/`. The numerical stages use Lean's standard library. The full join expects the previously certified physical/selector objects, the original 29,160-witness positive release, the chart-0 exclusion and the older chart-342 proof. Provide their directories with repeated `--dependency`. A split upstream cache should list all of its transitive object directories.

~~~sh
python -B p14_direct_subtrees.py --work /tmp/p14-direct --frontier
lake env python -B p14_direct_checkpoint.py --work /tmp/p14-direct \
  --dependency /tmp/coxeter-physical --dependency /tmp/coxeter-positive/kernel \
  --dependency /tmp/p14-root-zero --dependency /tmp/dead-options \
  --dependency /tmp/p14-direct-chart342 --resume
~~~

To include the original-clause pilot, add `--original-packet /tmp/marked-upper --dependency /tmp/p14-original` after building `P14UpperOriginal16384`. To replay a single cell without the previous positive or exclusion proofs, use `p14_direct_subtrees.py --run --work /tmp/p14-cell --dependency /tmp/coxeter-physical --path 3 411 275`. It rebuilds its direct checker from source. Numerical workers run serially with a 970,000 KiB resident-memory limit. The final positive and trust joins allow 1,040,000 KiB each.

The release prints the transitive axioms for the root theorems. They use only `propext`, `Classical.choice` and `Quot.sound`. The 165-file source and input manifest for the checked release including the optional pilot has SHA-256 `970192de2810276d0fd6ad2196237ff578d990fd6accb058ae7e1f7e9fa1c12f`.

From the output directory, `(cd sources && sha256sum -c --quiet ../direct-sources.sha256)` verifies every manifest entry.
