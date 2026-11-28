# Trivial-stabilizer marking counts

Each of the three largest inputs has 336 flags and 30 edge rows. A raw marking selects mutually compatible chart options. Its endpoint has to preserve the flag type, commute with ranks two and three, be involutive and close every prescribed polygon.

| Supplied table | Options | Distinct raw masks in the independent search | SHA-256 of sorted decimal masks, one per line |
|---|---:|---:|---|
| `p0_5` | 528 | 28,354 | `f7e873e0b6424f728ae37095b0425d24088c08534cda8e5100f80ebee2584d6e` |
| `p1_4` | 414 | 29,160 | `6e3a5ab290e9ef659c1ca33f061f0fa370d1fd2ee0308c440735b2e9a2aa5400` |
| `p2_5` | 366 | 31,912 | `ac7907d63a03c37e06b3c4e6123fe703a52d8c0932af038dd819f7a54ec0d8b0` |

`trivial_search.py` decodes the actual Lean literals and checks row incidence. Its C++ search propagates the closing edge of a partially traversed polygon. Each full result undergoes direct rank and polygon checks. `trivial_positive.py` takes the resulting masks as input, transposes their option bits and checks all returns independently. The inputs of these two computations are the same packed problem tables. Their algorithms and output roles differ.

`trivial_compact_cnf.py` blocks the proposed raw masks and finds a contradiction using only the original option variables. It records a geometric witness for each constraint added to exclude an open polygon. `trivial_search_compact.py` independently reconstructs each local implication from the actual signed literals and the indicated start flag. With python-sat 1.9.dev25 and CaDiCaL 1.9.5, the blocked formulas have 464,643, 151,139 and 133,160 clauses respectively. These external results agree with the earlier audit using extra SAT variables.

## Kernel boundary

`TrivialMask.masks_nodup` proves that two occurrences in the original ordered selector cannot have the same option mask on each of the three checked layouts. `split_count` partitions the original count on any supplied row. `certified_length` proves correctness of an adaptive search tape, including forced selections and rejected branches. `TrivialMaskExamples` certifies one explicit terminal on each large table and replays the whole small `p4_0` table. `TrivialMask.length_of_blocked_option_cnf` proves the route from distinct accepted witnesses and a certified contradiction to the original raw count. `TrivialPositive.fullSolution` relates a checked record column to the actual selector.

The independent 50-clause one-cap fixture also has an end-to-end projection proof. `SelectorCNF.FixtureBridge.fixture_endpoints` shows that every valid one-cap assembly agrees on all 56 lanes with one of two accepted endpoint words.

An exact nonterminal case on `p2_5` has **38 completions**. The theorem `TrivialMask.Prefix.completions` counts every original marking containing option IDs 1, 22, 43, 71, 89, 105, 119, 134, 157, 223, 233, 252, 259, 266, 269 and 273. These sixteen choices meet each of the first eighteen original rows exactly once. The certificate is generated solely from the problem table. Its 51 proof shards verify 2,714 search instructions, including all 38 accepted leaves.

In a separate certificate, `TrivialCompact.P25Slice.reached133164` proves a concrete learned clause for actual `p2_5` markings outside four explicit accepted masks. Lean checks the semantic interpretation of 55 original compact clauses, derives four clauses by 85 propagation hints and applies the result to the original selector. The four endpoint masks and their row coverage are checked as part of the proof. This consequence has the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

The full counts above remain externally reproduced. As of this checkpoint Lean has complete raw cardinalities for 32 of 35 tables. Finishing the other three requires concrete full-table checks on the inputs to the abstract count theorem or an exhaustive checked adaptive tape. Counts here are before the geometric equivalence and orientation quotients.

## Replay

From `formal/`, with the pinned Lean and mathlib setup in [the formal README](README.md), Python 3.12 and a C++17 compiler:

```sh
python -B generate.py
python -B trivial_search.py
python -B trivial_positive.py
python -B selector_cnf.py --check
python -B check.py --endpoint-only --build-dir /tmp/coxeter-endpoint
```

The optional compact formula replay also requires the python-sat version above:

```sh
for name in p0_5 p1_4 p2_5
do
    python -B trivial_compact_cnf.py "$name" || exit 1
done
python -B trivial_search_compact.py p0_5 p1_4 p2_5
```

To regenerate the small proof inputs, the tested ASCII LRAT command uses CaDiCaL 2.1.2 from the pinned Lean distribution. A different solver version can produce a different valid trace. The checked-in slice permits Lean replay without a SAT solver.

```sh
python -B trivial_search_indices.py
python -B TrivialMaskPrefix.py --check
# From formal/, after the optional p2_5 compact formula replay
cadical --no-binary --lrat .trivial-search/p2_5.compact.cnf .trivial-search/compact.lrat
# CaDiCaL returns status 20 for UNSAT
python -B bit_rup_chunks.py .trivial-search/p2_5.compact.cnf .trivial-search/compact.lrat --target 133164 --name P25Compact --original-vars --width 8 --output BitRupP25Compact.lean --ids-output .trivial-search/p2_5.compact.ids --check
python -B trivial_search_slice.py --check
```

## Conditional selector proof

Among original p2_5 marked solutions containing option 313 (zero-based), exactly one occurs. Its raw mask is archive row 5268. The kernel also checks an independent proof with the additional assumption that option 260 occurs. The compact packet reconstructs 582 Lean modules from signed clauses and propagation hints. Both proofs end at the original selector, including the positive witness. The other selections remain part of the upper-bound obligation. [Theorems, counts, and replay](bit_rup_replay.md)

## Positive witnesses for the full three-cap trivial-stabilizer table

The Lean kernel proves `Census.TrivialPositiveP25N31912.countLower : 31912 ≤ (fullSolutions p2_5).length`. It verifies the original incidence and option conditions, every polygon closure and strict ordering of the selected masks. The bit planes share work across records while the statement ranges over the actual original selector. The terminal theorems print only `propext`, `Classical.choice` and `Quot.sound`.

From the research directory, run the standalone release with a C++17 compiler, Python and the pinned Lean 4.24.0 executable.

~~~sh
python3 formal/trivial_positive_release.py --output /tmp/coxeter-positive --tables p2_5 --rss-kib 1700000
~~~

The driver stages source, regenerates the original table and the exact candidate masks, and builds its project dependencies from source. Candidate generation is untrusted. A `--resume` run checks the source and dependency freshness of reused objects. The complete upper bound on the same marked count is open.

## Chart options excluded at the root

For every original selection, `DeadOptions.Checkpoint` proves that its chosen mask misses lists of 57, 44 and 43 distinct options on `p0_5`, `p1_4` and `p2_5`, respectively. These are unconditional pruning theorems. Independently checked external certificates exclude 66, 110 and 69 options. They use only table incidence, row conflicts and polygon implications. There are no blockers for named solutions. Both sets of results concern nonoccurrence of individual chart options.

With the pinned Lean on PATH, run the following in the formal directory after generating the ordinary endpoint tables. The external pass uses the CaDiCaL binary bundled with the pinned distribution, verifies the geometric meaning of each input clause and replays the generated RUP trace. The Lean pass checks all 144 named exclusions against the original selector.

~~~sh
python -B check.py --prepare-endpoint
python -B dead_options_replay.py
python -B dead_options_packet.py
~~~

`DeadOptions.ExpandedCheckpoint` adds 20 kernel-checked exclusions for `p2_5`. The Lean totals are now 57, 44 and 63 in the same table order, or 164 overall. After the first Lean pass, run `python -B dead_options_split_replay.py` to check the extra source packet. All 65 extracted modules matched the audited source bytes. The fresh external proofs above cover all 245 exclusions. An independent table-automorphism enumeration groups the remaining 81 into 25 orbits; `python -B dead_options_symmetry.py` reproduces that external reduction. A Lean symmetry-transport certificate for those orbits is still needed.

## Three certified marked lower bounds and whole-table upper certificates

The original adjacent two-cap selector also has a kernel lower bound of **29,160**, proved by `Census.TrivialPositiveP14N29160.countLower`. The kernel also proves `Census.TrivialPositiveP05N28354.countLower` for 28,354 at one cap. Alongside the three-cap result this checks all 89,426 raw positive rows in the three trivial-stabilizer tables. Drop `--tables p2_5` from the standalone release command to regenerate and check all three. Each terminal theorem printed only the standard three axioms. These lower bounds count selector markings before ambient congruence.

Independent whole-root arithmetic packets give matching upper bounds for `p1_4` and `p2_5`. They regenerate deterministically and use no archive blockers at verification. Lean checks the general arithmetic tree theorem, a branched slice from a real whole-root packet, a separate 12-capacity rectangle and a two-mask cover. The checks of the complete compressed tables still run outside Lean. [Whole-table input, proof and replay](trivial_search_upper.md)

## Raw total over the supplied tables

`Census.originalMarkedCount p` is the length of the original `fullSolutions p` list, and `Census.markedTotal` sums those lengths over the 35 supplied tables. `markedTotal_decomposition` evaluates the other 32 terms to 442. `markedTotal_lower` joins this proof to the three checked positive releases to give **89,868 ≤ markedTotal**. `markedTotal_exact_iff` reduces equality to the three respective upper bounds 28,354, 29,160 and 31,912.

From `formal/`, with the pinned Lean and mathlib set up as described in the [formal README](README.md), run both stages. The second stage rebuilds the endpoint proof dependencies and consumes only the numerical proof modules produced by the first.

~~~sh
python -B trivial_positive_release.py --output /tmp/coxeter-positive --rss-kib 1700000
python -B check.py --endpoint-only --build-dir /tmp/coxeter-physical --positive-kernel /tmp/coxeter-positive/kernel
~~~
