# Physical rigidity of the Waterman and alternating links

In the family of eligible vertex-transitive tilings, the actual link has archive class 4 at a site exactly when the tiling belongs to the ambient isometry class of original selector `p4_0` (specimen 8). Class 5 characterizes `p5_0` (specimen 9) in the same sense. The equivalence includes orientation-reversing motions. The kernel-checked statements are `ForcedPhysical.waterman_iff` and `ForcedPhysical.alternating_iff` in `ForcedPhysicalEquivalence.lean`. The underlying source predicates and theorem names are in namespace `Census.Geometry.Recovery`.

The three ranks at a marked site send each of the 336 flags to its entry in the original selector. The Waterman projection has seven states, distinguished by their individual metric tags. The alternating projection has fourteen states, distinguished by the ordered pair of tags reached along physical rank words `[2,3]` and `[3,2,3]`. Both words stay around the same edge. Physical rank zero preserves those observations because it preserves the tag and commutes with ranks two and three. Both numerical registers have identity rank zero. The projection therefore carries the true rank-zero transition as well, even when two actual flag orbits have the same projected name. Induction on four-rank words gives equality of the entire rooted metric languages. The physical gallery theorem supplies an ambient motion mapping the two cell families.

For the reverse implications, the probes at the empty word, `[3,2,3]`, and `[2,3]` distinguish at least fifteen actual flag orbits in each class from 0 through 3. They distinguish seven in class 4 and fourteen in class 5. The named models have at most seven and fourteen orbits and are ambient-inequivalent. These bounds together with the six-class exhaustion determine the link class at every site of both named models. The independently constructed Waterman lattice has seven flag orbits, so the same argument identifies its ambient class with specimen 8. The original selector specimen 9 is covered by the checked result. The separate optional file `ForcedPhysicalChambers.lean` compares specimen 9 to the older six-mirror realization and requires the complete chamber dependency build.

## Reproduction

From the formal directory with the pinned Lean and previously built prerequisite modules, run

```sh
python -B local_link_forced.py --check
python -B local_link_forced_replay.py --prebuilt .local-link/olean \
  --prebuilt .physical-align --prebuilt .fan-local --prebuilt .one-release \
  --prebuilt .one-work
```

The default replay checks the six forced-link modules through `ForcedPhysicalEquivalence`. The numerical projection is proposed by Python and checked on all 336 flag rows in each of the two graphs against the original three rank tables and tags. The reported dependencies are `propext`, `Classical.choice`, and `Quot.sound`.

## Independent check of the ordinary chart inverse

`python -B local_link_forced_audit.py` reads `LocalLinkData.lean`, `Tables.lean`, the generated `LocalQuotientData.lean`, and `GeometricPhysicalChartData.lean`. Its two optional path arguments select alternative files for the generated inputs. It enumerates entire two-rank colored graph isomorphisms between directed-edge fibers by propagating each proposed root image in both directions. It checks component surjectivity and the reverse map, tag preservation throughout, exact equality with the finite allowed-base table, and the image of every stored edge-fan walk.

| Archive class | Complete rooted charts | Projected collisions | Positive option incidences |
| --- | ---: | ---: | ---: |
| 0 | 990 | 1,320 | 4,620 |
| 1 | 764 | 714 | 3,106 |
| 2 | 666 | 888 | 3,108 |
| 3 | 792 | 1,728 | 10,944 |
| 4 | 1,440 | — | — |
| 5 | 720 | — | — |

The 33 ordinary subgroup tables account for 26,428 projected symmetric relations, including both directions for self-pairings. Every projected relation either assigns two different targets to one source or equals an original option on its entire domain. Every original option occurs. Within a given table, one active source and target determine at most one option ID. These checks read the raw graph and table integers independently of the geometric chart generator and its proof hints. The arithmetic audit complements the Lean dictionary proofs.

The ordinary recovery theorem uses a numbering of actual ambient flag orbits that is bijective for the exact stabilizer mask. This hypothesis rules out a real chart taking the collision branch. Surjectivity alone suffices only at the later gallery and selector comparison stage. A physical chart exists here by vertex transitivity of the eligible tiling. The terminal dictionary theorem exports the existence of a congruent presentation. A separate proof requiring emptiness of one specified original table can instead retain its number through the intermediate `LocalLabels.selection` theorem.
