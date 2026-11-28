# Comparing an original selector at one base flag

An original raw choice consists of an index in the 35 literal tables and an index in the list returned by that table's `fullSolutions`. This definition retains any multiplicities in that list. A presentation also chooses a base flag in the selected table.

`Census.EndpointClassification.RawChoice.same_class` proves that setting the base flag to zero gives the same full ambient class. Its witness is the developed motion from the gallery connecting the two flags. This proof applies to every raw choice in the original program, including choices outside a proposed list of positives.

For any family of named presentations, `all_iff_compare` proves that every original presentation belongs to their ambient range if and only if every raw choice at flag zero passes the finite rank-and-type comparison against at least one of those presentations. The named presentations can use arbitrary base flags. This removes the factor for the number of possible flags from the residual coverage test. It retains the obligation to cover every original raw choice.

`upper_of_recovery` bounds the number of full ambient classes by the sum of the lengths of the 35 original output lists whenever these presentations cover the geometric quotient. It leaves the sum symbolic. The 31,912 three-cap count and the two outstanding original upper bounds are recorded separately. [Three-cap original count](p25_sparse_final.md) · [Original upper bounds](original_root_branches.md)

From the pinned Lean 4.24.0 environment, run the following from `formal/`.

```sh
lake env python -B gallery_checkpoint.py --build-dir /tmp/coxeter-endpoint-proof EndpointRawChoice
```

The three printed transitive axiom reports contain `propext`, `Classical.choice` and `Quot.sound`.
