# Positive raw subgroup certificates

The order-three subgroup of the three-cap link (`p2_1`) has exactly 22 raw markings. The order-three subgroup of the one-cap link (`p0_1`) has exactly 24. `Census.ThreeCapPositive.complete` and `Census.OneCapPositive.complete` identify each original `fullSolutions` list with explicit markings in its original order. The corresponding `endpoint_values` and `distinct_endpoints` theorems give all assembled endpoint words and prove that they are pairwise distinct. Each table has 112 flag states. Filtering by full stabilizer and ambient equivalence comes later in the census.

## Why pruning is sound

`PositiveSearch.search_eq` proves agreement with the original row-selection filter, including ordering and multiplicity, for arbitrary proposed hints. Each chart word has zeroes outside its domain on the flag range. A successful disjoint union therefore retains every chosen chart's prescribed endpoint on every flag it covers. Two chosen charts prescribing different values at the same flag exclude the branch. A polygon walk using only chosen chart predictions also excludes the branch if its recorded number of steps ends at a different flag. The checker falls back to the original search if a proposed rejection fails. The generator, geometry software, and SAT solver each lie outside this theorem's trusted base.

## Concrete checks

The generator reads the literal packed problem in `Tables.lean`. At each positive leaf it checks involution, tag preservation, rank commutations and polygon return. The Lean proof checks the hints, exhausts the branches in the first two rows, reassembles every endpoint word, and proves distinctness. The three-cap table has 1,086 chart conflicts and 796 failed polygon returns. The one-cap table has 744 chart conflicts and 487 failed polygon returns.

From `formal/`, run:

```sh
python three_cap_positive.py --check
python three_cap_positive.py --problem p0_1 --check
```

Omit `--check` to regenerate the Lean declarations. Build `Finite`, `Tables`, and `PositiveSearch`, followed by `ThreeCapPositiveData`, `ThreeCapPositive0` through `ThreeCapPositive3`, and `ThreeCapPositive`. The one-cap modules are `OneCapPositiveData`, `OneCapPositive0`, `OneCapPositive1`, and `OneCapPositive`. A single Lean job rebuilt the three-cap proof from fresh original prerequisite modules in 36 seconds, peaking at about 1.1 GiB. The one-cap proof took 18 seconds with prerequisites already built. The completeness, raw counts and endpoint values use `propext`, `Classical.choice` and `Quot.sound`. For both cases the endpoint-word distinctness theorem uses no axioms.

The independently geometry-derived SAT enumeration can be reproduced from the research directory with PySAT installed:

```sh
python audit_sat.py 2 1 /tmp/three-cap-raw.bin --solver minisat22
python formal/three_cap_positive.py --check --compare-raw /tmp/three-cap-raw.bin
python audit_sat.py 0 1 /tmp/one-cap-raw.bin --solver minisat22
python formal/three_cap_positive.py --problem p0_1 --check --compare-raw /tmp/one-cap-raw.bin
```

MiniSat22 found 22 three-cap and 24 one-cap models before exhausting their respective residual formulas. Both endpoint multisets agreed entry-for-entry with the generated witnesses. For the three-cap group, encoding each of the 112 entries as a little-endian unsigned 16-bit integer, sorting the 22 byte strings, and concatenating gives 4,928 bytes with SHA-256 `99ab313093ea4266bf1e77186434e0bcabaa51c737d81afe9b914ae40e15170c`.
