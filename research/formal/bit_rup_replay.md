# Kernel replay of the p2_5 option branches

The compact formula uses one Boolean per chart option. DIMACS option 314 is option 313 in Lean, and DIMACS option 261 is option 260. The row mask numbered 5268 in the zero-based archive is accepted. Its positive DIMACS options are

```
3 14 44 72 96 111 129 134 184 240 255 261 291 299 314 342 344 366
```

For the two-option branch, `Census.TrivialCompact.P25Branch.unique` proves that every selector in `fullSolutions problem` containing 313 and 260 has that mask. The theorem `count_prefix` proves the corresponding count is one. This uses one candidate blocker, 22 incidence rows, 200 conflicting-option clauses, 542 polygon clauses and the two assumed units. The checker derives the empty clause using 189 learned rows and 2,393 antecedents. The stronger single-option theorems `Census.TrivialCompact.P25Option314.unique` and `.count_prefix` give the same conclusion using option 313 alone. The single-option count uses 27 incidence rows, 1,069 conflicting-option clauses, 2,963 polygon clauses, the same blocker and one assumed unit. The complementary search over all p2_5 options remains a separate obligation.

## What Lean checks

`BitRupSparse.lean` assigns the negative literal of variable `v` the code `2*v` and its positive literal `2*v+1`. A learned clause starts a contradiction argument in which every literal of that clause is false. Each supplied propagation references a strictly earlier clause and identifies its proposed unit literal. The checker verifies that every other literal of that antecedent is already false. The unit makes its opposite false. Once the final antecedent is entirely false, the contradiction establishes the learned clause. Independently checked equalities join the exact falsified-literal masks of adjacent eight-hint fragments. The terminal learned row is the empty list.

Every resulting theorem quantifies over an arbitrary Boolean assignment until the separate selector proof supplies the input clauses. The raw archive is identified by ordinary integer coordinates. The SAT solver, the index map and the Python generators supply data to the kernel. The semantic bridge checks the actual literal lists against the option table. Printed axioms for both branch contradictions and counts are `propext`, `Classical.choice` and `Quot.sound`.

## Reproducing the numerical contradiction

From the formal directory with the pinned Lean 4.24.0 distribution available, place the canonical compact DIMACS and facts in `.trivial-search/`. Their SHA-256 digests are respectively `e8957d69f95b19093d0846afe411899872b9f14ee568aed129d17d882f3c6f8b` and `60c956cd02893482f66d7b379db73b3556524f66cbea2fa7d3042458c2190f01`. The following commands use stock Lean and its bundled proof-producing solver.

```sh
mkdir -p .rup-build
export LEAN_PATH="$PWD/.rup-build"
../lean-4.24.0-linux/bin/lean -j1 -o .rup-build/BitRup.olean BitRup.lean
../lean-4.24.0-linux/bin/lean -j1 -o .rup-build/BitRupSparse.olean BitRupSparse.lean
python bit_rup_branch.py .rup-build/pair 314 261 --olean-dir .rup-build
python bit_rup_branch.py .rup-build/single 314 --name BitRupP25Option314 --semantic-size 24 --olean-dir .rup-build
```

The generator preserves the order of the surviving clauses, drops candidate blockers whose masks omit an assumed option and appends unit assumptions. The file ending in `.inputs` maps each retained numerical leaf back to a one-based original compact clause. Negative entries give minus the one-based position of an appended unit. The same kernel source can be regenerated directly from signed rows and hints through `bit_rup_chunks.from_rows` and `bit_rup_branch.write_refutation`.

| Assumed DIMACS units | Numerical leaves | Learned rows | Antecedents | Empty LRAT row | SHA-256 of leaf index file |
| --- | ---: | ---: | ---: | ---: | --- |
| 314, 261 | 767 | 189 | 2,393 | 101527 | `a8c01530114cfadc08711e542d4f4e98e828f7881fbed85a307b82b43ac302e8` |
| 314 | 4,061 | 1,483 | 29,212 | 106584 | `4950b95a76b05514a31675de7f0e8ba1c2cd80bb34c40a137fba39a75da5c802` |

The two-option numerical build checked 47 modules serially in 46.40 seconds with peak sampled RSS 617,964 KiB. The single-option build checked 475 modules serially in 1,266.18 seconds with peak sampled RSS 1,091,200 KiB. The external unconditioned compact trace has 86,714 input leaves, 126,981 learned rows and 6,655,866 cited antecedents in the dependency closure of the empty clause. Applying the observed rates to 6,655,866 antecedents gives about 36 single-worker hours at the two-option rate and 80 hours at the single-option rate. Source generation at the one-option ratio would approach one gigabyte. These estimates omit the independent semantic proof costs and the additional indexing required for a larger dictionary.

## Independent arithmetic replay of the two-option proof

`BitRupCoprime.lean` represents each literal by a positive integer greater than one. Lean verifies that each token is coprime to the product of all preceding tokens and checks the literal encoding of every signed row. The product of a clause's tokens divides the product for the current falsified literals times the proposed unit token exactly when every distinct literal belongs to that enlarged set, for the distinct-literal clauses used here. After a successful unit step the checker multiplies the falsified product by the opposite literal's token. Inputs and LRAT antecedents come from the same compressed packet. Both proofs share the literal semantics and run in the same Lean kernel.

```sh
python bit_rup_coprime.py .rup-coprime --build
```

A fresh single-worker build verified `Census.BitRup.CoprimeBench.contradiction` in 53.27 seconds with peak sampled RSS 670,780 KiB, including the two base modules, the literal dictionary and the signed-row comparison. It printed `propext`, `Classical.choice` and `Quot.sound`. The 24 numerical shards alone took 15.31 seconds in the earlier isolated measurement. This replay checks the two-option branch independently using the same untrusted LRAT hints.
