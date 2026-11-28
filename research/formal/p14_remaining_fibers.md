# Exact counts for the residual adjacent-cap fibers

The nine residual fibers have matching exact bounds. The complete original table has 29,160 markings. The staged constructions and the terminal proof are recorded below. [Adjacent-cap theorem](P14OriginalCount.lean) · [Geometric census](fixed_metric_census.md)

For zero-based options `i,j`, `P14DirectSlices.cell i j` counts the literal original markings of the adjacent-two-cap trivial-stabilizer problem that contain both options. The grouped nine-cell lower theorem proves at least the positive-column count in each cell. The following matching upper certificates start with only the two selected charts and use the original compulsory rows, flag conflicts and polygon equations. [Pointwise lower bounds](p14_direct_four.md)

| Charts | Exact markings | Original row nodes | Row alternatives checked | Distinct implications | SHA-256 of generated source manifest |
|---|---:|---:|---:|---:|---|
| 2, 413 | 16 | 944 | 21,736 | 9,884 | `a058b40a3b26d77d6980afdc5787dd787bc1171a7dd8cdf189801ea90604ff0f` |
| 2, 411 | 496 | 2,074 | 45,088 | 12,131 | `31ef9b4d5968692b46e7bbe0e36564fd74397c91333397387c8e449dc6b27261` |
| 3, 410 | 376 | 1,900 | 39,652 | 8,534 | `e2ade4565ea7144d20d901c14a0ef70c949cff0b931ab07294661ba456c52465` |

The matching upper theorems are `Census.P14Direct2x413Src67557.upper`, `Census.P14Direct3x410Src67557.upper` and `Census.P14Direct2x411Src67557.upper`. All three report only `propext`, `Classical.choice` and `Quot.sound`. These counts include multiple markings whenever present in the original table.

## Reproduction

From `formal/`, use Lean 4.24.0 and the completed original 67,557-row geometric input bank. Repeated `--dependency DIR` arguments supply split object directories. The packet and input-bank generation commands are in the [signed clause certificate](p25_original.md).

```sh
python -B p14_direct_fibers.py /tmp/p14-2-413 /tmp/marked-upper 2 413 \
  --dependency /tmp/p14-original --build --resume
python -B p14_direct_fibers.py /tmp/p14-3-410 /tmp/marked-upper 3 410 \
  --dependency /tmp/p14-original --build --resume
python -B p14_direct_fibers.py /tmp/p14-2-411 /tmp/marked-upper 2 411 \
  --dependency /tmp/p14-original --build --resume
```

Each command regenerates its proof from the pinned row-choice packet. The generated `direct-fiber.sha256` lists all source hashes in filename order. Fresh builds use no compiled certificate pages from earlier runs. The default single worker allows 1,450,000 KiB resident memory per module.

## Shared and complement certificates

An independent complement proof establishes `cell 1 410 = 1128`. It binds the proposed 1,128 keys to the original clauses using 10,645 propagation steps. [Certificate and replay](p14_fiber_complement.md)

The following original fiber counts use the common 53,935-rule dictionary. Each upper root is paired with the independent positive lower theorem. [Shared row proof and replay](p14_grouped_counts.md)

| Charts | Exact markings | Original row nodes | Exclusion families |
|---|---:|---:|---:|
| 3, 413 | 368 | 3,012 | 5,564 |
| 1, 413 | 3,348 | 9,760 | 6,707 |
| 2, 410 | 4,016 | 11,654 | 9,393 |
| 3, 411 | 2,724 | 9,388 | 6,412 |
| 1, 411 | 16,096 | 35,364 | 9,484 |

`P14SettledMatrix.lean` collects 9 exact equalities. All nine entries of the residual matrix are settled. The one-cap table has a separate necessary and sufficient condition. [One-cap criterion](p05_central_bounds.md)

`ArchiveCensusFiberDischarge.lean` removes any proved list of pairs from the eleven-bound criterion. Its combined geometric application `counts_of_remaining` derives both cardinalities from the original upper bounds outside that list. The earlier five-cell physical join checked in 37.47 seconds at 5,576,964 KiB. The current numerical matrix checked in 15.55 seconds at 1,295,412 KiB peak RSS. Each exact equality and both earlier geometric roots report only `propext`, `Classical.choice` and `Quot.sound`. [Original eleven-fiber criterion](original_geometric_converse.md#eleven-explicit-fiber-bounds)

```sh
python -B original_census_join.py /tmp/residual --stage discharge --lean /path/to/lean \
  --dependency /tmp/previous-physical-join
python -B original_census_join.py /tmp/residual --stage matrix --lean /path/to/lean \
  --dependency /tmp/previous-physical-join --dependency /tmp/p14-fiber-1410 \
  --dependency /tmp/p14-2-413 --dependency /tmp/p14-3-410 --dependency /tmp/p14-2-411 \
  --dependency /tmp/p14-grouped
python -B original_census_join.py /tmp/residual --stage progress --lean /path/to/lean \
  --dependency /tmp/previous-physical-join --dependency /tmp/p14-fiber-1410 \
  --dependency /tmp/p14-2-413 --dependency /tmp/p14-3-410 --dependency /tmp/p14-2-411 \
  --dependency /tmp/p14-grouped
```

These commands use the prior physical join and all its transitive imports. Supply split object directories explicitly if they are outside the working-cache layout.

## Complete original table

`Census.P14OriginalCount.exact_count : (fullSolutions p1_4).length = 29160` has no hypotheses. The kernel checks that every pair from the original remaining rows and columns belongs to the nine-cell list. It applies the earlier necessity-and-sufficiency theorem for the original table and the independent distinct-positive lower bound. This final numerical join took 5.76 seconds at 1,292,432 KiB peak RSS and reports only `propext`, `Classical.choice` and `Quot.sound`. It completes the 34th of the 35 original marked tables. [Exact count](P14OriginalCount.lean)

```sh
python -B original_census_join.py /tmp/residual --stage p14exact --lean /path/to/lean \
  --dependency /tmp/previous-physical-join --dependency /tmp/p14-fiber-1410 \
  --dependency /tmp/p14-2-413 --dependency /tmp/p14-3-410 --dependency /tmp/p14-2-411 \
  --dependency /tmp/p14-grouped
```
