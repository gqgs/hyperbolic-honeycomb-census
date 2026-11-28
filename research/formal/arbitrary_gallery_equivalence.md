# Congruence from physical flag galleries

Let an eligible tiling have the three model solids at the prescribed metric, cover the Klein ball face to face, be locally finite in bounded distance windows, have inventory 8/24/24 at each material site, and be transitive on those sites under ambient isometries. A flag specifies its cell, a vertex, and its three ordered edge neighbors. Its observable is one of seven types measured by the three mutual neighbor distances. Its four moves cross the chosen edge, interchange the first two neighbors, interchange the last two, and cross the chosen facet.

**Theorem.** Two flags in arbitrary eligible tilings have the same observable after every finite word in the four moves if and only if an ambient isometry carries the whole first tiling and its specified flag onto the second tiling and its specified flag. The isometry is unique by its values at the four points. Both determinant signs are admitted. See `Gallery.rooted_iff` and `four_point_unique`.

1. `MarkedCell.naming` checks all 24 tetrahedral, 72 truncated-tetrahedral, and 144 truncated-octahedral model flags against seven canonical coordinate rows. Its witnesses are signed coordinate permutations preserving the relevant solid in both directions. The embedding of the corner frame transports this result to every physical flag. Consequently equal tags give a unique ambient alignment of the marked cells, and the four physical points determine the placed solid.
2. Translate the first tiling by this alignment. `Orientation.eligible_image_any` preserves eligibility even for an isometry moving the distinguished coordinate origin. The aligned flags agree in all their spatial data. Each internal move takes the same canonical coordinate row to the same new row in both copies. Across a facet, `SiteSphere.opposite_third` uses the outward halfspace to select the same next third point. Knowledge of the next tag suffices.
3. Induction on the word proves spatial agreement of the two reached flags. Every physical flag is reachable, every cell carries a flag, and the argument works in both directions. Thus the entire families of subsets of the ball agree. Conversely, each of the four actual moves commutes with any ambient isometry, and their measured types are invariant.

## A finite test against an original selector

`Gallery.intrinsic_root_test` replaces the quantifier over all words with a finite closure of pairs of orbit states. Each physical state count divides 336, so the pair graph has at most 112,896 states. `Gallery.intrinsic_test` fixes any source flag and tries the possible target states. Its Boolean is true exactly for full ambient congruence. The orbit numbering of an arbitrary mathematical tiling is chosen classically. The finite check is executable once its permutations and tag arrays are known.

For comparison with a supplied presentation, the target need not be minimized or have the same number of states. The map from its named states onto its actual orbit states preserves all four moves and the seven tags. As a result, `Gallery.selector_test` checks the original selector's named table directly against the arbitrary tiling's intrinsic machine. Its exact conclusion is ambient congruence with that selector's developed tiling. `Gallery.recovery_iff` identifies surjectivity onto *all* eligible ambient classes with the assertion that every intrinsic machine passes this finite test against at least one supplied selector. Proving that such a selector always exists still requires geometric or finite exclusion of all other machines.

Use the pinned Lean 4.24.0 and mathlib checkout. Prepare the generated endpoint inputs as described in [archive realization](archive_realization.md). An empty output directory rechecks the transitive local source closure one module at a time. Reusing the directory resumes the same build using source and dependency fingerprints.

```sh
cd research/coxeter-generalization/formal
lake env python -B gallery_checkpoint.py --build-dir /tmp/coxeter-gallery GeometricSelectorComparison
```

The final `#print axioms` statements report `propext`, `Classical.choice`, and `Quot.sound`. Classical choices include actual frames and physical flag moves. All seven coordinate representatives and the proofs tying them to the native solid definitions are in the Lean source.
