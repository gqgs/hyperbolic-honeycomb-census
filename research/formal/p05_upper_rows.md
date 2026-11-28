# Direct geometric upper certificate for the one-cap trivial stabilizer

Two independent external verifiers bound the original `p0_5` marked selector count by **28,354**. Each starts at the empty seed with the original row, chart and polygon data in `Tables.lean`. The existing Lean lower bound `Census.TrivialPositiveP05N28354.countLower` supplies the opposite inequality. Lean also proves exactly 12 completions for one nine-option seed in this certificate. Kernel verification of the whole upper bound remains open.

| Root row option, zero-based | 0 | 1 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|---:|
| Externally verified upper bound | 0 | 21,406 | 378 | 3,096 | 3,096 | 378 |

## Reproduce

Run from `formal/`. The first command uses only the Python standard library, `three_cap_positive.py`, the original `Tables.lean`, and the compressed row packet. The second compiles the standalone C++17 verifier. Each calculates the upper bound without an input count, positive model list, candidate blocker or SAT solver.

```sh
python -B p05_upper_python.py
python -B p05_upper_rows.py
python -B p05_upper_tamper.py
```

The generator first proposes the row tree using the reversible chart search. The native verifier then checks it independently. This command recreates the packet and prints its digest.

```sh
python -B p05_upper_rows.py --regenerate
sha256sum -c p05_upper_sources.sha256
```

The uncompressed row tree occupies 1,248,489 bytes. The XZ packet occupies 124,012 bytes and has SHA256 `cf7620ae123dc5aa7871d895ff0f3f144bfa466a8510d90bf2fc3316c5a9c811`.

## What the verifiers check

Each internal record gives an original row index, followed by a little-endian bitmap using one bit per original row option. Its subtrees follow in row order for the set bits. Byte 30 is a terminal. Both checkers reject invalid references, out-of-range bitmaps, truncated input, extra records and unsupported omissions. The full packet contains 203,593 records and 28,354 terminals.

A valid original selector chooses exactly one option in each of the 30 rows. Every installed chart fixes its directed flag steps. Charts that overlap at a source flag cannot both occur. At a start flag with polygon period `p`, any known prefix of `p−1` directed steps must close back to the start. Its endpoints identify at most one chart, as both checkers verify from the original table. A missing closing chart proves impossibility. An existing closing chart becomes another required option. The checkers precompute incompatible pairs by applying these rules to two positive chart choices.

At each split the checker tests **every** option of the specified row. It certifies 4,579,404 omitted options by previously established domain or pair conflicts and another 2,533,322 by conditional polygon closure. An included child inherits all forced options and adds its own row choice. At each terminal the checker verifies that the forced options hit every original row exactly once. This determines the entire marked selector and gives an upper bound of one, even before checking endpoint validity. Distinct row choices partition the possible completions. Summing their upper bounds gives the displayed conclusion. `TrivialMask.one_hit`, `split_count`, `TrivialChain.force`, `reject` and `TrivialRectangle.fullUpper` establish the corresponding mathematical rules in Lean.

The C++ verifier enumerates newly completed walks through each added arc. The Python verifier maintains the two endpoints and lengths of open path components. A closed cycle has length dividing the prescribed period. An open path has fewer than `p` steps, and at length `p−1` its endpoints determine the closing chart. Both verifiers check that disjoint chart domains have disjoint images, so their partial maps remain injective. The independent implementations agree on every branch disposition and terminal. The negative controls remove a satisfiable root branch while preserving syntax, replace it with a false terminal, alter the row bitmap and present a terminal at the empty seed.

## Checked Lean subproblem

```sh
python -B p05_upper_sample.py
python -B p05_upper_lean.py
```

The kernel build uses Lean 4.24.0 and recompiles the local dependency closure by default. The generator finds the seed in the actual stored tree at byte offset 965690. The 42 alternatives of its next row have 30 zero cases and 12 accepted complete cases. The generated proof checks all forced chart additions, concrete overlap flags, polygon witnesses and accepted terminals directly against the original selector. Its statement is

```lean
Census.P05UpperRows.Sample.completions :
  Census.TrivialMask.count Census.p0_5
    (Census.TrivialMask.mask [4,347,49,95,373,379,147,83,229]) = 12
```

The proof has no external-checker premise. Its axiom report contains `propext`, `Classical.choice` and `Quot.sound`. The two external full-root checks and the one unconditional Lean subproblem concern marked selectors for this fixed table. They make no additional geometric realization or equivalence claim.
