# Matching the 35 rooted targets to the original six archives

A target is a bit mask on the 732 candidate triangle rows, in the ordering used by the independently checked search. The archive uses the six literal integer vertex arrays and face lists in `LinkData.lean`. Its integer vectors have radius nine, so dividing each coordinate by three places the vertices on the radius-three sphere used by the search.

For each target the witness contains an archive index, an integer matrix `B`, and a list of correspondences between target rows and archive faces. Each correspondence specifies a permutation of the three corners. To find witnesses, the generator visits each possible ordered tetrahedral root in the archive. For its three radius-nine vectors `A_i`, row `i` of `B` is `2(A_0+A_1+A_2)-5A_i`. The checker verifies all nine entries of the identity `B^tB=225I` and compares the matched corners using integer coordinates. The search multiplies real coordinates by 11,475, so applying `B/15` to an archive vertex `v/3` gives search-coordinate numerator `255 Bv`.

`LocalFanArchiveCheck.lean` verifies whole-target coverage of the match list, whole-archive coverage, each source face bound, each corner permutation, and all coordinate identities. `GeometricLocalFanArchive.lean` proves that these checks give a real orthogonal linear equivalence taking the set of all unordered archive triangles onto the set of all target triangles. The generated theorem `ArchiveLink.target_of_class` establishes this for each of the 35 target masks. The multiplicities in the original archive order are 8, 12, 8, 4, 1, and 2. They count fixed-coordinate masks after a root triangle has been chosen.

`LocalFanArchiveInvariant.lean` counts ordered pairs of perpendicular vertices drawn from the corners that actually occur in the archive faces. In archive order the counts are 96, 76, 60, 72, 120, and 48. `GeometricLocalFanArchiveDistinct.lean` transfers the integer statistic to the vertices of the real face complexes. Its theorem `archive_class_unique` shows that an orthogonal congruence of two archive triangle sets forces equality of the archive indices. Reflections are included throughout.

`GeometricOriginalLocalLinks.lean` joins these certificates to the physical search. `ArchiveLink.unique_class` proves that for every eligible tiling and every material site there exists exactly one archive index whose entire triangle set agrees with that physical site in an orthogonal frame. `ArchiveLink.actual_coordinates` gives the frame and set equality. This uniqueness concerns the link at one site.

## Replay

Use pinned Lean 4.24.0 and the manifest in `formal/`. First generate the metric search data following [the search replay](local_fan_search.md), using `/tmp/coxeter-local` for its generated sources. Then run these commands from `formal/`.

```sh
python -B local_fan_archive.py --work /tmp/coxeter-local
lake env python -B gallery_checkpoint.py --generated /tmp/coxeter-local \
  --build-dir /tmp/coxeter-actual-link GeometricOriginalLocalLinks
```

The generator emits `LocalFanArchive00.lean` through `LocalFanArchive34.lean` and `LocalFanArchiveResult.lean`. These files can be regenerated. The replay driver rebuilds their transitive source closure and rejects unproved declarations or trusted native-computation axioms. The final geometric proof reports `propext`, `Classical.choice`, and `Quot.sound`.
