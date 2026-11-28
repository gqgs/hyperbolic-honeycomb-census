# Packed RUP bounds

Kernel theorem `Census.BitRup.UpperFlatPilot.fullSelectors` proves that every full selector of the original `p2_5` table satisfies the first 1,024 learned clauses of its whole-upper packet. These clauses have zero-based dictionary indices 54,960 through 55,983 and cite 5,331 antecedents. The proof verifies each of the 1,385 distinct original clauses they use against the selector table, including the chart-domain and polygon witnesses. It uses no blocked model or premise about SAT output. The remaining 803,073 learned rows of this packet, its complete counting tree and the `p1_4` full packet retain their separate external verification.

## Packed containment and table identity

A column places one integer mask in each base-`2^w` digit. The width `w` is 732 for `p2_5` and 828 for `p1_4`. A single bitwise containment on two packed integers implies the corresponding containment on each digit. `Lanes.subset_columns` proves this by projecting the least significant digit and the quotient, then applying induction. `Lanes.projected` binds an arbitrary ordered list of lookups, including repeats, to an immutable table using one packed equality and bounds on its digits. For the actual table, `pageOK` checks eight signed clauses per equality. The RUP tests use the extracted page digits.

The whole-upper packet uses one layer of independent unit inferences per learned clause. Under the negation of the target, each unit antecedent is contained in the union of the target and its supplied unit literal. The final antecedent is contained in the union of the target and the opposite literals of the forced units. `FlatLanes.check_sound` checks all unit antecedents in a batch of distinct targets with one packed containment. A second packed containment checks all final antecedents. `FlatLanes.extend` admits each learned row in order. `FlatLanes.broadcast_eq` proves that multiplying a target mask by a repeated-digit integer gives the same column as repeated individual lookups. No randomness or fingerprint equality enters the table proof.

Ordinary chronological RUP also admits a packed check. For each fragment `Lanes.check` reconstructs the proposed column of false masks by multiplying by a geometric series. It separately checks the first and last lanes and requires that every next lane contain only bits already false or forced false by the preceding unit. This validation covers the reconstruction even if the proposed arithmetic formula or untrusted data is wrong.

## Measured comparisons

The whole-upper comparison uses the same 1,024 learned rows, immutable dictionary, packed certificates, 32 Lean worker invocations and one worker at a time. Each declaration covers eight learned rows. Times include per-process startup and exclude the signed-clause and selector-semantic checks.

| Numerical implementation | Elapsed | Highest sampled RSS |
| --- | ---: | ---: |
| Packed individual event columns | 38.05 s | ≤561,640 KiB (whole numerical build) |
| Packed columns with algebraic broadcast of each target | 26.29 s | 499,660 KiB |
| Scalar one-layer checks using the same data | 24.64 s | 486,984 KiB |

The complete numerical prefix proof, including its immutable signed-clause interface and the final consequence theorem, built from a clean output in 60.68 seconds with peak RSS 561,640 KiB. Over the same full 1,024 learned rows with one 32-row check per module, broadcast took 25.54 seconds and 532,820 KiB, and scalar checking took 25.00 seconds and 521,504 KiB. Grouping the individual event columns reduced their cost. Both matched scalar comparisons were faster than the corresponding broadcast run.

A second run rebuilt the complete selector theorem from an empty output directory. Its 242 sequential Lean builds took 437.4 seconds after extracting the sources, with peak RSS 846,740 KiB when compiling `Tables.lean`. The numerical prefix finished in 56.42 seconds in this run. The 156 generated selector modules took another 153.16 seconds. The remainder includes the original selector foundation and its concrete indexed problem.

On the separate ordinary two-option `p2_5` conditional branch, the packed method proved the complete 189-row contradiction in 26.33 seconds and 541,316 KiB. The previous sparse-fragment pipeline took 46.40 seconds. With identical packed data and worker layout, the ordinary scalar recurrence took 10.21 seconds in numerical shards and packed propagation took 11.17 seconds. Across all 29,212 antecedents of the larger single-option branch, packed numerical shards took 133.56 seconds, including the 12 pilot shards. That measurement omits raw-row semantic verification and final aggregation.

## Whole-packet scale

| Packet | Learned rows | Cited antecedents | Mean literals per cited clause | Distinct reads in 32-reference windows | Distinct reads in 512-reference windows |
| --- | ---: | ---: | ---: | ---: | ---: |
| `p2_5` | 804,097 | 4,884,882 | 4.79 | 92.66% | 65.38% |
| `p1_4` | 1,048,897 | 6,296,552 | 5.06 | 92.67% | 65.50% |

Approximately 78% of learned rows have just two or three antecedents in each packet. Storing every immutable mask once at fixed width takes about 75 MiB for `p2_5` and 110 MiB for `p1_4`, before source indices and proof data. Shipping three full-width operands for each antecedent would consume about 1.25 GiB and 1.82 GiB respectively before Lean syntax or object-file overhead. The generator reconstructs the columns and stores packed local indices.

Linear extrapolation of the eight-row prefix's numerical timings gives about 6.3 scalar or 6.7 broadcast worker-hours for `p2_5` and 8.1 or 8.6 worker-hours for `p1_4`. The latter transfers a rate measured at the smaller `p2_5` width. Both estimates exclude processing the global signed-row dictionary, the universal source-clause proofs, the counting tree and costs of loading a much larger Lean environment. Neither full packet was submitted to the Lean kernel in this experiment.

## Reproduction

Run from `formal` with its pinned Lean 4.24.0 distribution. The first command reconstructs the upper packet into a temporary directory. It requires a C++17 compiler and python-sat 1.9.dev25 with its CaDiCaL backend. The subsequent extraction and kernel replay use Python's standard library and the pinned Lean executable. The earlier whole-packet workflow documents its source inventory and independent external verifier. [Whole-selector upper certificates](trivial_search_upper.md)

```sh
python -B trivial_search_upper_replay.py /tmp/marked-upper p2_5
python -B bit_rup_flat_upper.py .flat-prefix --directory /tmp/marked-upper --build --selectors
python -B bit_rup_flat_upper.py .flat-prefix --directory /tmp/marked-upper --sources
```

The extraction verifies the input and RUP bytes against `trivial_search_upper.sha256`, reconstructs the mathematical selector table from `Tables.lean`, and writes every Lean module to the fresh output directory. The generated `source-ids.json` retains original dictionary indices before local renumbering. Its SHA-256 is `60a27850cdeafeb23a695961aac44fda604601d6f99d0e14f1bfe0ff46fa06ab`. The SHA-256 of `generated.sha256`, covering the emitted Lean files and source IDs, is `5b9bf3f84eae02068a5d871f769599df60bb47781b06c6a6642259672a1f8b74`. The checked-in [prefix source inventory](bit_rup_flat_upper_sources.sha256) matches the output of `--sources`. Its two entries under `upper-packet/` name files in the supplied packet directory. The extractor can optionally reuse a previously checked dependency directory via `--prebuilt PATH`.

The final theorem prints `propext`, `Classical.choice` and `Quot.sound`. Concrete decidable claims use `decide +kernel`. For the matched timing runs, numerical profile and separate ordinary-RUP control, use the following commands.

```sh
python -B bit_rup_flat_control.py .flat-prefix --modes scalar broadcast naive
python -B bit_rup_flat_control.py .flat-prefix --band 32 --per-file 1
python -B bit_rup_flat_profile.py --directory /tmp/marked-upper p2_5
python -B bit_rup_lanes.py .lane-pair --case pair --build --scalar-control
```
