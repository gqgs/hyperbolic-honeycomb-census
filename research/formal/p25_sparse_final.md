# Sparse three-cap arithmetic and geometry joins

The sparse upper tree uses signed facts about the actual original selector output. For a matched fact with absolute clause ID below 457854, `P25Sparse.signed` proves that every selector in `fullSolutions p2_5` satisfies the stated signed row. The proof compares the compact dictionary with the final learned-clause bank, transports the certified set of signed literals at that ID, and applies `I0097_0393.selectors` at its verified limit 458416. Its module is `P25SparseBankSigned`.

`P25Sparse.listing_of_upper` proves that an upper bound of 31,912 makes the complete original mask output a permutation of the 31,912 previously certified positive masks. Distinctness and positivity give a subpermutation. The upper bound gives the opposite length inequality, so the subpermutation is a permutation. The proof preserves raw multiplicity and imposes no enumeration order. Its module is `P25SparseListing`.

`P25Sparse.geometric_of_upper` uses the full positive projection in [the three-cap projection package](coverage_columns.md). Given the same upper bound, every eligible original selection and every assembly realizing that selection lies in the ambient class range of the actual named models. Its quantifiers range over supplied `p2_5` systems and their eligible realizations. The converse for arbitrary hyperbolic tilings requires additional geometric recovery. This theorem is in `P25ArchiveUpper`.

All names above are in `Census.TrivialForest`. The concrete `signed`, `listing_of_upper` and `geometric_of_upper` proofs printed only `propext`, `Classical.choice` and `Quot.sound`. The generic dictionary transport `signed_of_bank` printed `propext` and `Quot.sound`.

## Reproduce

After building the prior sparse checker base, original positive package and signed-clause bank, run the following from `formal/` with Lean 4.24.0.

```sh
python -B p25_sparse_final.py .p25-sparse-join-clean --stage bank --lean ../lean-4.24.0-linux/bin/lean
```

The complete selector bank join took 225.84 seconds, with a sampled peak of 984,320 KiB. After building the projection coverage package, run the geometric reduction with `--stage conditional` in the same command. Its measured peak was 2,355,296 KiB in 133.06 seconds. `--resume` reuses the checked local modules when external prerequisites are unchanged. Extra object locations can be supplied using repeated `--prebuilt DIR` arguments.

## Unconditional terminal results

The canonical sparse root and all 164 preceding semantic pages passed. All three canonical subtree bounds and the chart-258 exclusion in `P25SparseGrafts` passed. Joining these results with the signed bank yields the following original-table theorems.

| Theorem in `Census.TrivialForest.P25Sparse` | Checked conclusion |
|---|---|
| `original_count` | `(fullSolutions p2_5).length = 31912` |
| `original_listing` | `(rawMasks p2_5).Perm (TrivialPositive.listed p2_5 TrivialPositiveP25N31912.columns 31912)` |
| `canonical_counts` | Prefixes `[365,269,259]`, `[270,259]`, `[271,259]` contain exactly 24,484, 448, 2,028 original solutions, respectively |
| `original_geometric` | Every eligible original `p2_5` assembly at any base flag belongs to the ambient-class range of the named models, for any models presenting the actual archive |

The canonical decomposition gives the first prefix weight one and the other two weight three. Its weighted sum therefore recovers 31,912. `P25SparseConsequences` checks that these counts follow from the exact total and the three upper bounds. `P25SparseOriginal` and `P25SparseOriginalGeometry` discharge the remaining inputs. All four terminal theorems print exactly `propext`, `Classical.choice` and `Quot.sound`. The terminal arithmetic module took 20.03 seconds and used 2,718,000 KiB. The isolated terminal geometry import took 10.29 seconds and used 4,398,640 KiB.

After building the shared bank, positive archive, projection bundle, `P25SparseRoot` and `P25SparseGrafts`, the complete command is

```sh
python -B p25_sparse_final.py .p25-sparse-join-clean --stage all --lean ../lean-4.24.0-linux/bin/lean
```

The default search paths include `.p25-sparse/proofs`, `.p25-sparse/olean`, `.p25-topology/olean`, `.p25-scope`, `.p25-seed-sym/olean`, `.wide-canonical` and the geometry and positive releases. The final geometry import should run as one isolated worker with at least 4.5 GiB available. The numeric and geometry trust boundaries remain the original selector and the actual named developed models. A classification of arbitrary geometric inputs still requires recovery of the presentations and the corresponding results for the other tables.
