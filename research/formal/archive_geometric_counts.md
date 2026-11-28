# What the geometric counts prove

The 10,242 entries of the original register represent exactly **10,242 full ambient congruence classes** of actual eligible tilings. The inverse image of this set under passage from orientation-preserving congruence to full congruence has exactly **10,612 classes**. Exactly 370 full classes split into two. The other 9,872 each have an orientation-reversing symmetry. Mirror images are included even when the chosen archive representative has the opposite handedness.

`Census.ArchiveAmbient.Certified.named_full_card` counts the range of the original tagged family in `Geometry.Classes`. `named_proper_card` counts its entire inverse image in `Quotient Geometry.oriented`. The injections `lower` and `proper_lower` realize the same numbers as lower bounds for the unrestricted geometric quotients. The full and proper quotients of the entire eligible family are also finite by recovery of an original presentation and passage to its two possible handednesses.

The three proofs supplying the count are independent in their roles. The signed flag invariant separates all 10,242 full ambient classes for any choice of their witnesses. Reading the minimized flag graph determines which witnesses admit an improper symmetry. For actual geometric tilings each full class has one or two proper classes according to that symmetry test. Injectivity allows their disjoint fibers to be summed over the literal register. [Full ambient separation](archive_inequivalence.md) · [Certified archive orientation](archive_orientation.md) · [Geometric fibers](oriented_classes.md)

The complete marked count and the geometric recovery theorem prove that the named full classes exhaust all eligible tilings. The unrestricted theorem states both quotient cardinalities together. [Final theorem and replay](fixed_metric_census.md)

## Coverage of the entire eligible family

The original unrestricted propositions `Geometry.CensusClaim` and `Geometry.OrientedCensusClaim` are each equivalent to surjectivity of the named family onto the set of all eligible full ambient classes. `ArchiveCensusReduction.lean` proves both equivalences in Lean. It also proves that this surjectivity is equivalent to the conjunction of two specific statements.

1. Every eligible full ambient class contains a tiling realized by some supplied original selector and base flag.
2. Every supplied selector and base flag realizes the full ambient class of some named record.

The first statement holds for every eligible input. The original raw selector can use base flag zero. All 35 original tables now have complete counts, and every one of their 89,868 original positions has a checked named assignment. [Geometric converse](original_geometric_converse.md) · [Complete marked total](OriginalMarkedCensus.lean) · [Last original table](P05OriginalCount.lean)

## Replay the final geometric join

Use Lean 4.24.0 and the pinned mathlib. First build the physical, positive and named releases, the numerical ambient certificate and the orientation certificate using their linked instructions. The final command recompiles only four geometric modules. For split upstream builds, supply additional object directories with repeatable `--dependency` arguments. The runtime option `lake env` supplies the installed mathlib libraries.

~~~sh
lake env python -B archive_proper_release.py --work /tmp/coxeter-oriented-geometry \
  --ambient /tmp/coxeter-ambient --orientation /tmp/archive-orientation-lean \
  --dependency /tmp/coxeter-physical --dependency /tmp/coxeter-archive \
  --dependency /tmp/coxeter-positive/kernel
~~~

The checked root declarations in all four modules report only `propext`, `Classical.choice` and `Quot.sound`. The final geometric count and converse equivalences each used about 3 GiB peak resident memory on this replay. [Upstream build commands](archive_realization.md)
