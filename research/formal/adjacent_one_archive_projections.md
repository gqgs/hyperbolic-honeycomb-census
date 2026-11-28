# Projection of raw one-cap and adjacent-cap selectors onto the named archive

Lean proves named ambient coverage of every position in both original positive banks. There are 28,354 positions at `p0_5` and 29,160 at `p1_4`. Several raw positions can represent one ambient class. The original assignment packet gives a candidate named target and flag relabeling at each position.

| Original source | Named target table | Distinct positive positions with checked coverage |
| --- | --- | ---: |
| `p0_5` | `p0_0` | 7,034 |
| `p1_4` | `p1_0` | 10,112 |

`ArchiveProjection.P05.coverP00` and `ArchiveProjection.P14.coverP10` prove `ArchiveCoverage.Covered` for every position in the respective certified bitset. This quantifies over all actual assemblies and arbitrary base flags for the source and target masks. For each assignment, Lean checks the fixed positive ranks, metric tags and the endpoint action at 30 representatives of the rank-(2,3) components. Commutation transports endpoint agreement to the remaining flags.

The two disjoint sets give 17,146 checked positions. The 442 small-table positions and all 31,912 three-cap positions have separate coverage proofs. These first two targets account for 49,500 of the 89,868 reported original positions when combined with the already settled tables. The identity assignments below extend this coverage. [Three-cap proof](coverage_columns.md) · [Finite comparison and marked counts](original_raw_comparison.md)

## Replay

Build the dependencies from the [projection package](coverage_columns.md) and [original positive columns](trivial_stabilizers.md). From `formal/`, set the object paths to those builds. In the split local release layout the following commands check one module at a time.

```sh
python -B archive_projection_columns.py .projection-columns --targets p0_0 p1_0
args=(--lean lean --prebuilt .coverage-columns/build --prebuilt .trivial-positive/p0
      --prebuilt .trivial-positive/p1 --prebuilt .branch-intersections/olean
      --prebuilt .trivial-positive/clean/kernel --prebuilt .one-release)
lake env python -B coverage_columns_release.py .projection-columns --manifest numeric.modules \
  "${args[@]}" --numeric-rss-kib 770000
lake env python -B coverage_columns_release.py .projection-columns --manifest geometry.modules \
  "${args[@]}" --prebuilt .archive-cover --prebuilt .trivial-positive/p2 \
  --prebuilt .archive-positive --prebuilt .archive-edge --prebuilt .archive-orientation \
  --prebuilt .anchor-fast --prebuilt .anchor-static --prebuilt .anchor-packet \
  --prebuilt .one-work --geometry-rss-kib 3300000
```

The SHA-256 of the original compressed assignment packet is `fb228e26fc1d017dbf4f9cf5b3f51ab125c33846f0d5f806eb9b4b62b344be5e`. The 22 generated Lean sources, concatenated in filename order as name, zero byte, and source bytes, have SHA-256 `d5ffb050736132e3960851829dd2c50aebab6824e7e464a4a00a7317d5e2ed88`. The successful maximum sampled RSS was 769,448 KiB for the numerical modules and 2,420,168 KiB for the geometric modules. The terminal coverage roots report `propext`, `Classical.choice` and `Quot.sound`.

## Identity assignments

A second certificate identifies 3,032 one-cap and 3,682 adjacent-cap positive positions with a named entry on their own original table by the identity map. For these positions the literal original positive columns give the same option mask as the named register, so every valid assembly at every base realizes that named class. The two `image` and two `size` roots use `propext` and `Quot.sound`. The geometric joins also allow `Classical.choice`.

Generate with `python -B archive_projection_identity.py .projection-identity`. Replay the same two serial commands above with output directory `.projection-identity` and the additional argument `--prebuilt .trivial-positive`. The numerical manifest has SHA-256 `723467ea164c38c02dc5e438b30c43d9c0705142e8c41251343b34e591b59ca0`, and the geometry manifest has SHA-256 `cac573811e147e5e3126109dbd70d942478dd8f6da8127708d3b32ebe3f23968`.

`Census.ArchiveProjection.p05_disjoint` and `p14_disjoint` check that the full-target and identity bitsets do not overlap in each original bank. The respective `p05_total` and `p14_total` count their unions at exactly 10,066 and 13,794 positions. Thus 23,860 of the 57,514 positives in the two outstanding tables have a checked assignment at this point, leaving 33,654. Across all 35 tables the total checked here is 56,214 of the 89,868 reported positions.

After both numerical packages, add their output directories and the original-column dependencies above to `LEAN_PATH`, then run `lake env lean -j1 ArchiveProjectionDisjoint.lean`. The terminal two union counts print only `propext` and `Quot.sound`.

## Assignments transported by the original link symmetries

Two generators on each original table permute its flag labels and original positive indices. Lean checks each of the 528 one-cap option columns and 414 adjacent-cap columns under the same row permutation. Thus an already covered positive position and its image have ambient-congruent developments. Applying the two generators to the identity assignments gives all 18,192 one-cap and 14,728 adjacent-cap self-target positions. A kernel projection onto a named record is now known for 25,226 of 28,354 one-cap and 24,840 of 29,160 adjacent-cap positions, after including their disjoint full-stabilizer targets. The remaining 7,448 positions have proper nontrivial stabilizer targets and are discharged below. With the settled 32,354 positions on other tables the total at this stage is **82,420** of 89,868.

`Census.ArchiveProjection.Routing.P05.properAndSelf` and `P14.properAndSelf` prove geometric coverage at all positions of their corresponding unions. The generators can be replayed without repeating positive membership:

```sh
for source in p0_5 p1_4; do
  for g in 1 2; do
    python -B archive_projection_switches.py .projection-switches "$source" "$g"
  done
done
python -B archive_projection_orbits.py .projection-orbits
```

Use the serial `coverage_columns_release.py` invocation above for each of `ArchiveSwitchP05G1.modules`, `ArchiveSwitchP05G2.modules`, `ArchiveSwitchP14G1.modules` and `ArchiveSwitchP14G2.modules` in `.projection-switches`. Then replay `orbit-numeric.modules` and `orbit-geometry.modules` in `.projection-orbits` with the additional prebuilt directories `.projection-switches`, `.projection-identity`, `.projection-columns`, `.trivial-positive` and `.wide-canonical`. The SHA-256 over ordered, de-duplicated module names, zero byte and source digests is `322d6c4c5ba2fca11776542c917f5357d5b5a0a9d4996ba441df9e93622dc1d2` for 281 switch modules and `a99d2221642ddd2c37e5fe0c6fed2fc9832f1916edd1180051c8da5d4886fe6c` for 114 orbit modules. The terminal geometric proofs report only `propext`, `Classical.choice` and `Quot.sound`.

## Terminal proof on every listed position

The remaining assignments need 70 named representatives, 19 one-cap and 51 adjacent-cap. On the one-cap side 1,052 raw seeds give 3,128 raw positions after relabeling. On the adjacent-cap side 2,160 seeds give 4,320 positions. Lean certifies each seed at the edge representatives, the original chart permutations, and the bit identities that cover the full positive column banks. The resulting statements are

| Original table | Actual positive bank | Theorem in `Census.ArchiveProjection.Routing` |
| --- | ---: | --- |
| `p0_5` | 28,354 positions | `P05.Proper.covered` |
| `p1_4` | 29,160 positions | `P14.Proper.covered` |

Each theorem is quantified over every original position below the displayed width. It gives `ArchiveCoverage.Covered` on the original selected mask, so it applies to every valid assembly and every base flag. The proofs account for 57,514 positions on the two remaining tables and therefore for **all 89,868 listed positive positions** across 35 tables. The two whole-table upper inequalities still determine whether the literal lists exhaust the original marking counts. [Geometric count criteria](original_geometric_converse.md)

After the existing packages, run `python -B archive_projection_representatives.py .projection-proper` and replay its `numeric.modules` and `geometry.modules` serially using the preceding object paths plus `--prebuilt .projection-orbits`. The 151 numerical and 9 geometric sources have combined digest `7bf453065ea0f22d5086a139119a92db9556f342501875e145e4982fe4b153db` under the preceding module-manifest convention. The two terminal joins peaked at 2,446,056 and 2,455,728 KiB. Both report precisely `propext`, `Classical.choice` and `Quot.sound`.
