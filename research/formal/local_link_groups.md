# Typed symmetries of the six verified link archives

The full group here consists of permutations of the 336 ordered physical triangles that preserve all three ranks and the ordered metric type. The row IDs are exactly the lexicographically sorted ordered triples of `audit_geometry.Geometry.flags`. The row proofs identify these triangles, their ranks and their Gram matrices with the six literal coordinate archives in `LinkData`.

| Case | Link | Full typed group order | Original subgroups verified | Representative subgroup indices |
|---:|---|---:|---:|---|
| 0 | One cap | 6 | 6 | 0, 1, 2, 5 |
| 1 | Adjacent two caps | 4 | 5 | 0, 1, 2, 3, 4 |
| 2 | Three caps | 6 | 6 | 0, 1, 2, 5 |
| 3 | Opposite caps | 12 | 16 | 0, 1, 2, 3, 4, 7, 8, 11, 14, 15 |
| 4 | Zero caps | 48 | Full group only in the original tables | 0 |
| 5 | Alternating four caps | 24 | Full group only in the original tables | 0 |

## Completeness

`LocalLinkTables.automorphism_list` proves that each actual typed automorphism equals exactly one indexed permutation. The generator computes a path from flag zero to each physical flag. The kernel verifies the endpoint of every path. A map commuting with the three ranks is therefore determined everywhere by its value at flag zero. To restrict that value, follow a short list of rank words from zero and from a proposed image, and compare the resulting metric types. The six cases require 2, 3, 4, 2, 1 and 2 words, respectively. Their longest lengths are 2, 4, 10, 2, 0 and 2. Every surviving image is identified with the value at zero of a listed permutation. For each permutation the kernel checks its inverse, its three rank equations and its type equation at every flag. Both orientations are allowed.

The group index orders agree with the original lexicographically ordered 30-vertex permutations, applied to all three coordinates of each flag. Identity, inverse and multiplication are checked against the flag action. Agreement at the root suffices for the product equation after the rank equations have been verified.

For cases 0 through 3 the kernel checks all 64, 16, 64 and 4,096 possible subset masks. It tests identity, inverses and products. The surviving lists include every individually indexed subgroup used by the original inputs. `LocalLinkTables.allSubgroups` is a bijection from these list positions to the actual subgroups contained in the typed automorphism group. `subgroup_masks` gives the membership test directly for an arbitrary such subgroup. `conjugacy_classes` proves that equality of the recorded representative indices is equivalent to conjugacy by an actual typed flag automorphism. `canonicalRepresentative` additionally proves that each chosen representative is a fixed point of the representative assignment. The full mask is the actual typed group in every case. Cases 4 and 5 use that mask in their original tables. An assertion that a geometric stabilizer for one of those links must be full would require a separate geometric argument.

## Rebuild

The shared physical-row package is built first. From `formal/` using the pinned Lean 4.24.0 binary and the earlier geometry releases, run

```sh
python -B local_link_tables.py .local-link-rows-clean --run --lean ../lean-4.24.0-linux/bin/lean
python -B local_link_symmetry.py .local-link-sym-clean --rows-dir .local-link-rows-clean --run --lean ../lean-4.24.0-linux/bin/lean
```

The first command regenerates 54 Lean modules. The second regenerates and checks 150 Lean modules serially. A clean regeneration of each command's inputs matched the compiled sources byte-for-byte. The ordered digest for the 150 symmetry modules is `89ab8f9c9ccfda649e2d031070faa77c0aca2231a9f9f5c35e7d4cf7210f7cb3`. Each module contributes its UTF-8 name, a zero byte and the 32-byte SHA-256 of its source. `--resume` can reuse an interrupted check with the same fixed imported releases. Use repeated `--prebuilt DIR` arguments for other existing geometry-object locations.

The public Lean entry points are `Census.LocalLinkTables.rows` in module `LocalLinkPhysical`, and the modules `LocalLinkGroups`, `LocalLinkSubgroups`, `LocalLinkConjugacy` and `LocalLinkInventory`. The latter provides `group_counts`, `subgroup_counts`, `canonicalRepresentative`, `fullMask` and `unsplitLists`. Concrete group and subgroup conclusions print only `propext`, `Classical.choice` and `Quot.sound`. Numeric checks use kernel reduction. The largest successful geometric group inventory module used 2,696,256 KiB sampled RSS. The physical-row module used 2,691,492 KiB.
