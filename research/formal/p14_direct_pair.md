# Two original adjacent-cap branches

In the `p1_4` selector table, exactly 292 markings contain both charts 1 and 409, with no further options prescribed. Exactly 292 contain both 1 and 412. These are disjoint fibers because 409 and 412 belong to the same compulsory row. The counts precede any equivalence of markings or honeycombs.

The `(1,409)` upper checks a complete subtree of the fixed blocker-free row tree. Its 1,667 nodes examine all 33,376 alternatives. Of 10,292 geometric implications, 3,735 use signed source clauses from the first 16,384 already checked original inputs. The verifier checks a geometric collision, polygon path, or prior implication tape for each remaining rule. No positive solution blocks the upper search. The lower uses bit-plane intersection on the separately certified 29,160 distinct positive witnesses.

A flag relabeling takes 409 to 412 and fixes 1, 2, and 3. Lean checks the forward and inverse flag-state permutations and all 414 original charts, including their action on flags. The kernel also rejects a control that permutes two chart images and updates the inverse consistently while retaining the wrong flag action. Transport preserves every chart bit of a valid marking and induces an injection on each specified fiber. Applying the same transport in the other direction proves the fiber counts equal. This also yields exact unconditioned single-chart counts of 99 for chart 260 and 27 for chart 374.

`P14DirectPair409.full_after_pair` gives the exact unrestricted reduction. Let `C(i,j)` count original markings containing both charts. The total is

```text
584 + ∑_{i∈{1,2,3}, j∈{408,410,411,413}} C(i,j)
    + 2 (C(2,409) + C(3,409)).
```

`P14DirectPair409.upper_of_fourteen` proves that the fourteen remaining bounds in the matrix of `p14_direct_checkpoint.md` imply an unrestricted upper bound of 29,160. Exhaustion of those fourteen cells remains open in this release.

## Replay

From `formal/` with Lean 4.24.0, first build the direct-tree checkpoint documented in `p14_direct_checkpoint.md`. Supply its object directory as well as its transitive original-selector, positive-family, chart-0, chart-342 and geometric source-prefix directories. The selector object directories must also supply `EndpointTransportChecks`. The transport and numerical joins use the Lean standard library. Add individual split upstream caches with extra `--dependency` options.

~~~sh
lake env python -B p14_direct_pair_release.py --work /tmp/p14-direct-pair \
  --dependency /tmp/p14-direct --dependency /tmp/coxeter-physical \
  --dependency /tmp/coxeter-positive/kernel --dependency /tmp/p14-root-zero \
  --dependency /tmp/dead-options --dependency /tmp/p14-direct-chart342 \
  --dependency /tmp/p14-original --original-packet /tmp/marked-upper --resume
~~~

The generator supplies witnesses for kernel reduction. The release audits each transitive axiom report, screens the proof sources, and hashes input and generated source bytes. It uses one numeric worker at a time. The fixed subtree stage uses the same 970,000 KiB worker limit as the prior direct checkpoint. The symmetry and join stages default to 1,015,808 KiB. No geometric-class exhaustion follows from these selector counts.
