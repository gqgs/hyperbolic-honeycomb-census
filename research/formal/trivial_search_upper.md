# Whole-selector arithmetic upper certificates

Two external certificates bound the original number of marked selectors by 31,912 for `p2_5` and by 29,160 for `p1_4`. Both bounds start at the empty seed. An independent Python verifier checks the actual flag table, each propositional inference, every row split, and every terminal. Lean now proves the full unrestricted three-cap count of 31,912. [Final three-cap proof](p25_sparse_final.md)

For the adjacent-two-cap packet Lean has checked all 67,557 original signed clauses, the first 1,024 learned clauses and separate exact chart-pair counts. The whole adjacent-cap upper of 29,160 is still open in Lean. The full-table packet below has a separate external replay. [Original signed bank](p25_original.md) · [First derived clauses](p14_absolute_prefix.md) · [Nine remaining chart pairs](p14_direct_four.md)

| Checked external packet | Universal input clauses | Derived RUP clauses | Cited antecedents | Positive internal row nodes | Terminal upper ones |
|---|---:|---:|---:|---:|---:|
| `p2_5` | 54,960 | 804,097 | 4,884,882 | 19,933 | 31,912 |
| `p1_4` | 67,557 | 1,048,897 | 6,296,552 | 18,356 | 29,160 |

## Reproduce the complete numerical proof

Run from `formal` with a C++17 compiler and python-sat 1.9.dev25 available to Python. The compact clause generator uses its CaDiCaL 1.9.5 backend. The release stores the SHA256 of each of the six final compressed files in `trivial_search_upper.sha256`. The packets occupy 10.6 MB and 13.4 MB compressed, respectively. The full build can use a fresh temporary directory.

```sh
python -B trivial_search_upper_replay.py /tmp/marked-upper p2_5 p1_4
```

To verify a copy of those packets, only the committed table sources and Python standard library are required.

```sh
python -B trivial_search_upper_replay.py /tmp/marked-upper p2_5 p1_4 --verify-only
```

The generator first constructs universal polygon consequences, using the existing compact formula as a source of proposed constraints. The upper-proof builder discards every candidate blocker. The standalone verifier constructs an empty blocker table, rejects any block hint, and accepts only a positive original row, an overlapping pair of chart domains, or a witnessed polygon implication. It reads no positive model list or target count while inferring the numerical upper bound.

`trivial_search_bcp.cpp` proposes the proof by splitting an original row, tracing Boolean unit propagations, and learning reusable implications. `trivial_search_trim_upper.py` retains only the dependency closure of the root. `trivial_search_check_upper.py` independently verifies each surviving step. It implements the RUP check by marking every literal of the target clause false, replaying the uniquely remaining literal of each cited prior clause, and requiring the last prior clause to be entirely false.

For a row-tree node with seed M, an excluded alternative i carries a universal clause consisting only of negatives of options in M together with the possible negative of i. A remaining alternative cites an earlier node whose seed is contained in the union of M and i. The sum of those earlier upper bounds bounds every selector extending M. At a terminal, each positive chart is a seed option or is forced by a universal clause. The fixed positive charts hit every original row exactly once. Consequently any completion has the same option mask, which has at most one occurrence in the original selector list. Each such leaf contributes one as an upper bound regardless of its own endpoint validity.

## Lean scope

`Census.TrivialUpperTree.root_upper` proves this complete arithmetic argument from the actual problem's `Good` row layout, the universal validity of its clause dictionary, successful checks of its concrete node table, and an empty final seed. `clauses_of_RUP` connects this hypothesis to kernel-validated original clauses and the existing `BitRup.Sparse.replay`. Kernel replay of the full two multi-million-hint tables, together with all their concrete matching arithmetic nodes, remains outstanding. A separately checked lower bound does not discharge any of those concrete upper obligations.

`trivial_search_tree_sample.json.xz` is a self-contained 864-byte slice of the complete three-cap packet. It includes retained numerical node 38452, its two terminal children, 45 original table facts and 19 derived RUP clauses. The slice needs neither python-sat nor the full certificate. Its SHA256 is `385944dc0234593e37516a3dabed129a4b8caf6fbcb3993cbeb053a1b09d1882`.

```sh
python -B trivial_search_tree_sample.py
```

The resulting `Census.TrivialUpperTree.P25Sample.upper` has no remaining clause or arithmetic-premise hypothesis. It bounds by two the number of original `p2_5` solutions containing its concrete seed. The sample can also be recovered with `--extract /tmp/marked-upper`. The generic soundness and sample theorems report only `propext`, `Classical.choice`, and `Quot.sound`.

An independent table-only test fixes charts 1, 54, 105, 119, 190, 233, 252, 259, 267, 269, 308, 333, 359 and 365. The three remaining determining row choices have sizes one, two and six. Kernel theorem `Census.TrivialRectangle.P25Sample.upper` proves an upper bound of 12 by querying solely rows 3, 4 and 10. Its proof generator reads the packed source table directly and evaluates neither candidate validity nor an archived candidate list. Run `python -B trivial_search_rectangle12.py` to emit it. Generic theorem `TrivialRectangle.bound` also proves the product bound for arbitrary determining-coordinate domains.

For the one-cap trivial-stabilizer table `p0_5`, a native direct count of the blocker-free universal formula gives 28,354. The plain row traversal used 2,134,338 internal splits and 822,717,350 unit steps. A second native calculation using the exact closing-chart rules and conditional row-domain bounds gave the same empty-seed upper number with 32,111 internal splits. A 124,012-byte portable geometric packet now gives the same full upper bound. The two external checkers replay it independently. [One-cap packet and commands](p05_upper_rows.md)

## Simultaneous implication check

Every derived clause in both complete certificates has a stronger property. Each nonfinal antecedent has exactly one surviving literal with respect to the **initial** negation of the proposed conclusion. The opposites of these simultaneous units, together with the initial negation, cover the final antecedent. All 804,097 and 1,048,897 rows passed this numerical check. The facts for a given clause can therefore be checked independently and combined once.

`Census.TrivialUpperTree.Flat.valid_sound` and `.replay` prove this rule correct for clause masks. `Census.TrivialUpperTree.FlatSample.upper` applies it to the same three genuine numerical nodes, starting from the actual 45 unconditional input clauses. The stored large-packet SHA manifest also matched a second construction of the compact formula and the export from scratch.

```sh
python -B trivial_search_flat.py
python -B trivial_search_flat.py --directory /tmp/marked-upper
```

## Minimal source inventory

The standalone quantitative checker uses `trivial_search_check_upper.py`, `trivial_search_compact.py`, `trivial_search.py`, `three_cap_positive.py` and `Tables.lean`. Full production of the two external certificates additionally uses `trivial_search_upper_replay.py`, `trivial_search_upper.sha256`, `trivial_search_trim_upper.py`, `trivial_search_bcp.py`, `trivial_search_bcp.cpp`, `trivial_compact_cnf.py`, `trivial_search.cpp`, and the existing research-root `audit_geometry.py`. The separate native conditional-domain experiments are reproducible with `trivial_search_upper.py` and `trivial_search_upper.cpp`.

The mathematical kernel adapters are `trivial_search_rectangle.lean`, `trivial_search_group_cover.lean`, `trivial_search_upper_rules.lean` and `trivial_search_tree.lean`, with the existing indexed chart table, RUP library, row-conflict table and original selector foundation as prerequisites. The small packet contributes `trivial_search_tree_sample.py` and its XZ fixture. Generated Lean shards can be reconstructed from source. Coding and review of the large kernel reductions remain separate from questions of geometric realization and historical priority.

The alternative numerical verifier and Lean mask rule are `trivial_search_flat.py` and `trivial_search_flat.lean`; the former regenerates `trivial_search_flat_sample.lean` from the same tiny packet.

## First unconditional propagation block

`Census.BitRup.UpperFlatPilot.fullSelectors` proves that all original `p2_5` selectors satisfy the first 1,024 learned clauses of the whole-root certificate, along with all 1,385 original input clauses they use. The kernel discharges each input from a row, clash or polygon witness and checks 5,331 references to earlier clauses. There are 803,073 further learned clauses on this table, followed by the quantitative tree checks. The tested packing strategies and their fresh source inventories are available in the [prefix replay](bit_rup_lanes.md).

The complete original premise bank now has stable absolute clause IDs. Lean verifies all 54,960 entries for every original selector. [Geometric premise checker](p25_original.md)


## Independent small packets for the other two tables

The direct geometric row checker also starts at the empty selector on the adjacent two-cap and three-cap tables. A C++17 checker verifies every omitted option from the original chart data. A separate Python checker maintains open polygon components and reconstructs each forced closing chart. Both return the upper bound without consulting a positive model or a target count. The packets regenerate byte for byte.

| Table | Compressed bytes | Tree nodes | Upper bound |
|---|---:|---:|---:|
| `p1_4` | 22,732 | 88,157 | 29,160 |
| `p2_5` | 52,400 | 137,959 | 31,912 |

~~~sh
python -B direct_upper_tables.py p1_4 p2_5 --regenerate --python
~~~

The three unrestricted table totals are externally reproducible by these small packets. The full original-selector upper inequalities have separate Lean obligations. The proven lower inequalities hold unconditionally.

A cumulative, unconditional kernel theorem now proves that every original three-cap selector satisfies all 54,960 input clauses and the first 99,328 learned clauses, for every absolute ID below 154,288 in the actual final dictionary. [Typed and scalar proof](p25_term_pages.md)
