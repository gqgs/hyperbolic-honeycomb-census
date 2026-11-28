# Proper-subgroup endpoint proofs

The three cap links with nontrivial proper stabilizers can be checked directly on their small flag quotients. Each named `complete` theorem identifies the original ordered `fullSolutions` list with explicit lists of selected option IDs. `endpoint_values` reassembles every matching packed endpoint word, and `distinct_endpoints` proves that no two words coincide. The counts measure raw markings for a specified subgroup. They precede both exact-stabilizer filtering and equivalence under a change of root frame.

## Proof methods

Every finite chart in the supplied table contributes zero outside its domain. `PositiveSearch.search_eq` shows that a successful disjoint assembly retains every selected endpoint lane. A pair of incompatible chart predictions or a fully forced polygon walk returning to the wrong state therefore excludes the entire branch. `PositiveTape.runTape_eq` lets an untrusted compact tape propose these failures while using exactly the original ordered row branches. Table data, incomplete hints and badly addressed tape records cannot change the equality.

`PositiveCores.block_sound` proves that a conflict on a checked option set invalidates every larger selection containing it. `runCores_eq` then checks each tape rejection by comparing integer option masks against the certified catalogue. The same short polygon conflict can occur in many partial markings. Certifying it once keeps the replay smaller. The joining lemmas make explicit which original row choices each piece covers. A successful leaf still runs the original `valid` checker.

## Verification

Run `python -B positive_batches.py p1_1 --check` from `formal/`, substituting the desired table ID. The generator reads `Tables.lean`; it reconstructs the raw geometry independently of the SAT output only insofar as this supplied finite table is its starting input. For instance, to cross-check the table against a fresh geometry-derived SAT problem, install the paper's pinned PySAT dependency and run these commands from the research directory.

```sh
python audit_sat.py 1 1 /tmp/two-cap-raw.bin --solver minisat22
python formal/positive_batches.py p1_1 --check --compare-raw /tmp/two-cap-raw.bin
```

Compile `PositiveSearch`, `PositiveTape`, and `PositiveCores` after `Finite` and `Tables`. For each `ProperCHJ` table compile `ProperCHJData`, all numbered `ProperCHJB*` files, and finally `ProperCHJ`. A single Lean process with synchronous elaboration limits memory. The complete, raw-count, and endpoint-value theorems use `propext`, `Classical.choice`, and `Quot.sound`. The explicit arithmetic word-distinctness theorems use no axioms. Every concrete proof uses kernel reduction.

## Checked results

| Table | Meaning | Raw markings | Sorted independent record SHA-256 |
| --- | --- | ---: | --- |
| `p1_1` | Adjacent two caps, subgroup 1 | 56 | `90247492fd922e9b0a697655cb77701d2c79a026f45604720de678b92fa0d6b9` |
| `p0_2` | One cap, subgroup 2 | 20 | `aeade56516a5d8ac2a3d6d59ea9b682986dd6a85820a37b118748725d191a19d` |
| `p1_3` | Adjacent two caps, subgroup 3 | 152 | `6346d0c19e5663b8c4cf755553a71509a5cbbbea005291f42d1e6a45c76738ef` |

Each hash sorts the 168-entry unsigned little-endian 16-bit records as byte strings before concatenation. The SAT multiset comparison checks every entry and its multiplicity independently of solver model order.

## Adjacent two caps, subgroup 3

`Census.Proper1H3.complete` identifies the entire ordered list `fullSolutions p1_3` with the 152 explicit option lists in `markings`. Applying the original assembler yields exactly `endpointWords` in order, and `distinct_endpoints` proves that those words are pairwise distinct. This is a count of raw marked systems on a 168-flag quotient. The separate geometric classification still needs the stabilizer and ambient-equivalence arguments.

The generator charges for both tape nodes and accepted leaves when it partitions this table. Each accepted leaf evaluates the full endpoint predicate. The resulting 63 branch modules check 1,949 terminal subtrees. The aggregate joins them over the original row choices. The geometry-derived MiniSat replay enumerated 152 projected models and returned UNSAT after blocking them. Sorting the unsigned 16-bit records gave the same multiset and SHA-256 as the kernel input.

A fresh run rebuilt all 70 project modules in 9 minutes 41 seconds using Lean 4.24.0, with up to two branch workers. Peak sampled RSS was 1,509,096 KiB for the catalogue, 959,844 KiB for a branch module and 1,228,676 KiB for the final join. The three list/count/assembly theorems print only `propext`, `Classical.choice` and `Quot.sound`. The proof of endpoint distinctness prints no axioms.

A focused replay requires Python and the pinned Lean 4.24.0 toolchain. From `formal/`:

```sh
python -B generate.py
python -B positive_batches.py p1_3
proof_dir=$(mktemp -d)
for f in Finite.lean Tables.lean PositiveSearch.lean PositiveTape.lean PositiveCores.lean \
    Proper1H3Data.lean Proper1H3B[0-9][0-9].lean Proper1H3.lean
do
    LEAN_PATH="$proof_dir" lean --root=. -j 1 -s 49152 -o "$proof_dir/${f%.lean}.olean" "$f" || exit 1
done
```

For the independent SAT comparison from the research directory:

```sh
python -B audit_sat.py 1 3 /tmp/p1-3-raw.bin --solver minisat22
python -B formal/positive_batches.py p1_3 --check --compare-raw /tmp/p1-3-raw.bin
```
