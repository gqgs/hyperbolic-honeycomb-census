# Conditional exact counts for the three-cap trivial stabilizer

Theorems `Census.TrivialCompact.P25Option314.count_prefix` and `Census.TrivialCompact.P25Branch.count_prefix` count the original marked selector list `Census.fullSolutions Census.p2_5`. Requiring option 313 gives exactly one marked solution. Requiring both options 313 and 260 also gives exactly one. The companion `unique` theorems identify its mask as

```text
75153385046210101758415451090822751562040965102806860571939014179092334097728281401389533131606154144125034500
```

The option IDs are zero-based. The same solution is record 5268 in the ascending decimal mask export with SHA256 `ac7907d63a03c37e06b3c4e6123fe703a52d8c0932af038dd819f7a54ec0d8b0`. The formal statement uses the displayed integer. The unrestricted count of 31,912 and geometric classifications require additional theorems.

## Replay

From the formal directory, this command generates the full 582-module source bundle in any new directory and checks every generated source against `trivial_search_packet.sha256`.

```sh
python -B trivial_search_packet.py /tmp/p25-conditional-sources
```

The endpoint runner builds the two root modules `trivial_search_branch_p25` and `trivial_search_option314` using the project's pinned Lean 4.24.0 toolchain. The release adapter is `trivial_search_packet.emit(output_directory)`. It also returns the generated module names in dependency order. Only the Python standard library and committed sources are required to reconstruct them. The solver is needed only by the maintainer when creating an independently proposed replacement trace.

The 77,968-byte XZ packet contains original DIMACS literal rows, their source clause IDs, the chart/row/overlap hints, the two branch units and the ordered positive antecedents of the dependency closure of each refutation. Its SHA256 is `70c427e664beb703cc244b5a32ed78f5d3bc2e440f233977ae711872f4fab3f0`. The generated-source manifest has SHA256 `317c4348aa41486968092a3c8b6b6032f8219f361e81b051d539484770b893ff`. Regeneration in two fresh directories produced byte-identical sources. The 47 and 475 numerical modules also match the independent original solver-slice exports.

| Fixture | Initial clauses and units | Derived clauses | Cited antecedents | Final original conditioned LRAT ID |
|---|---:|---:|---:|---:|
| 313 and 260 | 767 | 189 | 2,393 | 101527 |
| 313 | 4,061 | 1,483 | 29,212 | 106584 |

## Why the selector count follows

A true selector supplies a Boolean valuation on the original option indices. For an edge row, its unique selected chart satisfies the corresponding clause. Two incompatible chart domains cannot both be selected. Walking the installed charts through all but one edge of a prescribed polygon forces its closing chart. A failing index lookup or an incompatible forced chart then rules out that partial assignment. Lean checks the dictionary against every actual chart and validates each used clause in the original option coordinates.

Each refutation uses one additional blocking clause derived under the assumption that the selected mask differs from the displayed candidate. Every edge row of this candidate has exactly one hit. If a true selector contained every candidate option, the same row constraints force equality of complete masks. Thus a different selector mask satisfies the blocking clause. The numeric traces derive the empty clause after adjoining the specified positive unit or units. Kernel reduction checks the witness for each unit-propagation step. Each branch also replays the original ordered selector's accepting leaf, establishing existence and exact multiplicity.

`#print axioms` for both uniqueness and count theorems reports `propext`, `Classical.choice` and `Quot.sound`. The emitters, native search and CaDiCaL supplied witnesses. Lean checks the clauses, semantic implications and final statements. The independent numerical replay of the larger branch took 1,266 seconds with peak resident memory of 1,091,200 KiB on the audit machine. The semantic checks were run separately with one worker.
