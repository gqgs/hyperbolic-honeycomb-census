# From a marked site link to the actual symmetry subgroup

Let $X$ be a family satisfying `Geometry.Eligible`, let $o$ be one of its sites, and let $G$ be a proposed typed flag graph. A row of the actual site consists of an incident cell and an ordering of its three edge neighbors at $o$. Ranks 1 and 2 reorder the neighbors. Rank 3 crosses the facet determined by the first two. The seven types are intrinsic metric signatures. These data define a marking when an equivalence of row sets preserves the three ranks and the metric types.

In `Census.Geometry.Recovery.RootLink`, `ofRows` constructs that marking from a finite test. Supply a 336-row graph, a root row, a proposed actual flag for each row, equality across all 1,008 directed rank transitions, and all 336 metric-type equalities. A path from one proposed image reaches each actual flag by the proved site connectivity. Hence the proposed images exhaust the actual rows. Equality of cardinalities gives injectivity. For a recognition proof given in terms of words, `recognize` takes equality of the two rooted return languages and equality of the types reached by each word, with the candidate rank involutions and candidate reachability. It constructs the same kind of marking.

For any marking, `ambient_iff_motion` identifies a subgroup $H$ of the full rank- and type-preserving permutation group of $G$. Each of its elements comes from a unique ambient symmetry preserving $X$ and fixing $o$. A proposed link automorphism belongs to $H$ precisely when it takes a single chosen flag to the same global symmetry state (`ambient_single_flag`). Equality of two local automorphisms at one flag implies equality everywhere by connectedness and commutation with the rank moves. This uses the full ambient group, including any orientation-reversing symmetries.

The equivalence `states` identifies the $H$-orbits of local flags with all global flag orbits. Vertex transitivity makes every global orbit meet the selected site. The equivalence preserves all three site ranks (`intertwine`) and all seven types (`typed`). Its cardinality times the order of $H$ is 336 (`cardinality`). Within each orbit of the full typed link automorphism group, two images $a x,b x$ have the same global state if and only if $ba^{-1}$ belongs to $H$ (`coset_test`). Thus these are right cosets $Ha$, with a separate base flag in each full-group orbit. Changing the marking conjugates $H$ by the resulting typed graph automorphism (`ambient_conjugate`).

The conditional input for an arbitrary eligible family is the comparison of its physical root flags to a supplied link. The next obligations are to prove that one of the supplied links passes that comparison, identify the concrete archived permutation groups and subgroup coverage with the typed link automorphisms, and match the resulting quotient orderings and rank-zero endpoint map to the archived register presentations. The subgroup $H$ is defined using global ambient symmetries of the family. Its index and precise membership generally require additional global information.

All four modules are hand-written. From `formal/`, after building `GeometricGlobalGraph` as in [arbitrary_recovery.md](arbitrary_recovery.md), run

```sh
lake env bash -ec '
  export LEAN_PATH="$PWD/.checked:$LEAN_PATH"
  for m in GeometricLinkAction GeometricLinkQuotient GeometricLinkLanguage GeometricLinkConjugacy
  do
    lean -M 960 -s 49152 -j 1 --root=. -o ".checked/$m.olean" "$m.lean"
  done
'
```

The displayed theorems report `propext`, `Classical.choice`, and `Quot.sound`. No search output or generated table is needed by these four modules.
