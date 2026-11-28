# Separating realized archive records

Lean proves that the 10,242 named register positions give pairwise inequivalent tilings under the full ambient isometry group. The tiling at every position is a development of an original accepted selector on one of the supplied tables. Its family is locally finite, covers the Klein ball face to face, and is vertex-transitive. At each vertex the incidence is eight tetrahedra, 24 truncated tetrahedra and 24 truncated octahedra from the fixed metric models at `cosh(edge)=8`.

`Census.ArchiveAmbient.Certified.lower` has type `Nonempty (Fin 10242 ↪ Geometry.Classes)`. `distinct` proves injectivity for the actual position-to-class map. `distinct_of_models` holds for every choice of original selector witness and developed base flag at every position. `attained_lower` lands in the range of the supplied presentations and `presentation_lower` lands in their quotient by rooted-observation equivalence. These are lower bounds. Proving that every eligible geometric tiling occurs in this archive is a separate obligation.

## Replaying the complete lower bound

Use Python 3 with NumPy, the pinned Lean 4.24.0 toolchain, and the project's mathlib environment. From `formal/`, prepare the checked upstream geometry, positive and named-register releases as in `one_cap_checkpoint.py`, `trivial_positive_release.py` and `archive_positive.py`. The final runner takes those directories as inputs.

~~~sh
lake env python3 -B archive_ambient_release.py \
  --work /tmp/coxeter-ambient --physical-dir /tmp/coxeter-physical \
  --positive-kernel /tmp/coxeter-positive/kernel \
  --archive-dir /tmp/coxeter-archive --resume
(cd /tmp/coxeter-ambient/proof-sources && sha256sum -c --quiet ../proof-sources.sha256)
~~~

The runner regenerates the compact packet and verifies the original `Tables.lean` and `RuntimeData.lean` digests. Every record's transition lookups, four finite arithmetic rounds and position inverse are kernel-checked. The static geometric bridge certifies 21 local observation words decoding 217 local types, all anchor roots, return paths and option-support dictionaries across 15 tables. Any ambient congruence would preserve both the link case and the minimum of the fourth-round observation over all anchor flags. The checked inverse recovers the original archive position from that pair. Orientation reversal is included throughout.

The terminal Lean axiom reports list only `propext`, `Classical.choice` and `Quot.sound`. The additional 2,970-file generated proof-source manifest has SHA-256 `a26159d5d400bf917e88e3849930116de2b900d951806be731833da9fc3f9def` and includes its upstream named-archive manifest. Numerical workers run serially by default with a 1,250,000 KiB RSS bound. Geometric joins permit 4 GiB RSS and 1 GiB anonymous memory.

## Kernel-checked one-edge test

In the adjacent two-cap trivial-stabilizer table `p1_4`, ranks 1–3 move a flag within its vertex star. Eighteen words in these ranks distinguish 84 rooted local types. Exactly four flags have the same local type as flag zero. From each of these four roots, follow each of 18 specified local paths, cross rank zero, and read the resulting local type. Encode the 18 observations in base 128 and take the least of the four integers.

Every ambient congruence preserves the resulting integer. It preserves the observed metric flag type along every rank word, and every source root has a matching target root. Restricting to the selected local type preserves this correspondence in both directions. The two minima must therefore agree. This uses full ambient congruence, including orientation reversal. Folded presentations with different numbers of flags do not invalidate the minimum argument.

`ArchiveEdge.actual` uses the original selector theorem for a named mask to justify its deterministic trace word. `ArchiveEdge.congruent_keys` proves the minimum invariant. For each checked index, `original_mask` identifies its literal mask in `m1_4`. `distinct` proves that mapping the index to its actual ambient congruence class is injective.

From `formal/`, with the pinned Lean 4.24.0 and mathlib environment, first build the positive, physical and named-register releases as in `archive_positive.py`. With those three checked directories available, use the following command. A smaller replay adds `--first 128`. Both use the same profiles and masks.

~~~sh
lake env python3 archive_edge_classes.py --output /tmp/coxeter-edges \
  --archive-dir /tmp/coxeter-archive --positive-kernel /tmp/coxeter-positive/kernel \
  --physical-dir /tmp/coxeter-physical --run --resume
~~~

The full target is `Census.ArchiveEdge.P14.lower : Nonempty (Fin 1070 ↪ Geometry.Classes)`. The 128-record target is `Census.ArchiveEdge.P14.Prefix128.lower`. A split numerical build can provide its already checked shard directory with `--positive-dir`. Normal numerical workers have a 1,600,000 KiB resident-memory limit and run serially. Geometry uses the archive runner's separate 4 GiB resident and 1 GiB anonymous limits.

## Whole-register computation

The following two independent algorithms read `Tables.lean` and `RuntimeData.lean` and assemble the rank-zero transition from the original option bits. Both also check that the selected option domains partition each flag set. Run them after `generate.py` with Python 3 and NumPy.

~~~sh
python3 archive_colors.py
python3 archive_anchor_refinement.py
~~~

The first starts with the seven metric flag types across all 3,421,845 flag states. Each refinement sorts complete tuples consisting of the current color and the colors of all four ordered neighbors. The least state color distinguishes 10,226 records at depth 38 and all 10,242 at depth 39. SHA-256 of the 10,242 minima, as little-endian signed 32-bit integers in register order, is `d8af063a75a0631d1ced53251ee6eb7dead48f5ede4d3f28dde8bcd54ba685ba`.

The second first refines using only ranks 1–3 on the 15 original tables. The five link families have mutually disjoint positive-rank languages. In each family it picks one common local type and retains every flag of that type as a possible root. This leaves 53,682 roots across the archive. A probe follows a fixed positive-rank word and crosses rank zero. It reads the destination's local type and follows a positive-rank return word selected by that type. These words are shared across all subgroup tables for a link family. The default probe indices are explicit in the source. Complete integer-tuple comparisons give the following numbers of distinct minimum colors.

| Link family | Retained roots | Probe paths | One crossing | Two crossings | Three crossings |
| --- | ---: | ---: | ---: | ---: | ---: |
| One cap | 18,247 | 12 | 569 | 2,447 | 3,053 |
| Two adjacent caps | 14,848 | 11 | 711 | 3,297 | 3,744 |
| Three caps | 20,585 | 12 | 456 | 2,996 | 3,443 |
| Waterman | 1 | 1 | 1 | 1 | 1 |
| Alternating four caps | 1 | 1 | 1 | 1 | 1 |

The SHA-256 of the three-crossing minima is `c191ed7f9aabe98d465dd00cb7ba1db536c1970918b94d3f68a24e334f9eaf03` using the same encoding. A separate unsigned 64-bit polynomial recurrence on these same probes gives all 10,242 distinct minima after four crossings. A numerical collision in that recurrence could conceal a difference. Its soundness for distinguishing two different reported values follows from equality of all rooted observations under congruence.

`ArchiveColor.minima_eq` and `ArchiveColor.anchorMinima_eq` prove the general invariance statements in Lean. `ArchiveEdge.decoded_observation` proves that a single intersection with a per-table option mask certifies each crossed-edge observation in a realized record. The full Lean replay uses all 53,682 anchor roots and the four-crossing recurrence. The depth-39 and three-crossing Python/NumPy checks use complete tuples and provide independent numerical comparisons.

The projected transition packet can be regenerated by a separate support-mask traversal.

~~~sh
python3 archive_anchor_support.py --output /tmp/anchor-support.json.xz
~~~

The packet records 629,314 transition fields and 7,142 reusable option-support masks. The generator checks every field against the assembled endpoint, computes the fourth-stage minima using Python integer arithmetic, and checks their uniqueness within each link. Its JSON digest is `882eb0d06d0717636eb2c5af9e96d7c7114ce9487bdc5432cb4aef2b87d21096`. The compressed packet is 241,744 bytes with SHA-256 `28f15bc6961394fe55f3b7490e856ceebf4c8aa473d33d2d6b242ed27f45aff3`. The little-endian unsigned 64-bit fourth minima have digest `00159b6c5317533fe1350be40e5c60f9c24dc17ea032e1f8c895f220c0b34f1f`.
