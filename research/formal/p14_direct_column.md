# The missing chart in the adjacent-cap row

In the original 414-option table `p1_4`, chart 408 occurs in zero complete marked selectors. Thus all three entries in column 408 of the first-row/last-row matrix vanish, independently of their other choices.

`P14DirectColumn.last_row_support` identifies the exact support of the last mandatory row. Original positive witness indices 0, 296, 5816, 25132 and 25428 realize its five other charts 409 through 413 respectively.

The certificate refutes the single assumption “chart 408 is present.” It uses 6,810 signed input clauses. There are 6,764 geometric clauses, 45 negative units for previously proved absent charts, and one positive unit for the assumption. Of the geometric clauses, 5,011 are matched with their exact signed literal lists in the first 32,768 clauses of the existing original-source bank. Lean checks the other 1,753 as mandatory rows, face-overlap constraints, or polygon consequences. The negative units use the previous 44 `DeadOptions.P14` exclusions and the independent chart-0 proof. Each of 4,562 derived clauses is checked by reverse unit propagation. Together they use 126,028 antecedent references and end at the empty clause. The proof reads no positive selectors and uses no solution-blocking clauses.

`P14DirectColumn.chart408` proves the raw singleton count is zero. `P14DirectColumn.full_after_column` combines it with the checked 292-marking pair in `p14_direct_pair.md`. If `C(i,j)` counts complete original markings containing both chart options, the unrestricted total is

```text
584 + ∑_{i∈{1,2,3}, j∈{410,411,413}} C(i,j)
    + 2 (C(2,409) + C(3,409)).
```

`P14DirectColumn.upper_of_eleven` proves the eleven corresponding upper bounds in `p14_direct_checkpoint.md` would give the unrestricted 29,160 upper. Verification of those bounds remains open here.

The 67,557-clause source subset alone admits an assignment satisfying those clauses, all 45 known negative units and the chart-408 assumption. The assignment hits every mandatory row except row 0. Check it independently with `python -B p14_direct_zero_probe.py --subset-control --packet /tmp/marked-upper`. The Lean refutation receives additional geometric constraints through independently checked literals.

## Replay

First build the adjacent-cap pair checkpoint, the original source prefix of length 32,768, and their transitive dependencies. From `formal/` under the pinned Lean 4.24.0, give the following command the actual paths to those object directories. The release checks in one serial process at a time with a 970,000 KiB worker budget.

~~~sh
lake env python -B p14_direct_column_release.py --work /tmp/p14-column \
  --dependency /tmp/p14-pair --dependency /tmp/p14-direct \
  --dependency /tmp/p14-original --dependency /tmp/p14-root-zero \
  --dependency /tmp/dead-options --dependency /tmp/coxeter-positive/kernel \
  --dependency /tmp/coxeter-physical --dependency /tmp/p14-direct-chart342 \
  --original-packet /tmp/marked-upper --resume
~~~

The checked packet is `p14_direct_zero408.json.xz`, 219,296 bytes, SHA-256 `d7fbe45433188c443647b86e48e3a0dacd6c47f15d52388d5f6ed6693b21f49f`. Its literals and reverse unit propagation schedules are proposals to the verifier. The exact candidate was generated with `python -B p14_direct_zero_probe.py --full-clause-dir ORIGINAL_GEOMETRIC_INPUTS --work /tmp/p14-core --charts 408 --passes 12 --timeout 25` and the CaDiCaL bundled with the pinned Lean distribution. Replay uses the packaged proposal directly. The full generation directory contains the project's `p1_4.compact.cnf`, associated geometric metadata and `p1_4.dead.cnf`; the search discards every solution blocker and the dead-option goal disjunction.

The 535-entry release source manifest is `p14-column-sources.sha256`, SHA-256 `ca8213886b9621016410595c5a68132a549222dbc60dfafd199c79bf21c4d37d`. The six audited terminal declarations have only `propext`, `Classical.choice` and `Quot.sound` in their transitive axiom reports.
