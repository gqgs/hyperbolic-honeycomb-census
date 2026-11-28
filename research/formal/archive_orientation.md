# Orientation of the 10,242 archived realizations

Exactly 370 records in the original tagged archive realize tilings whose full ambient symmetry group preserves orientation. Each realization of each of the other 9,872 records admits an orientation-reversing ambient isometry. The three link families with positive counts contribute 104, 144 and 122. The Waterman and alternating four-cap records each admit a reversing symmetry.

The kernel declarations `Census.ArchiveOrientation.archive_orientation` and `archive_complement` count the literal `Archive.records`. The theorem `record_realization` identifies the geometric predicate with the symmetry condition for any original selector and base flag realizing the record. The theorem `reversing_iff` expresses its negation by existence of an ambient reversing symmetry. These statements concern the named archive. A count of oriented congruence classes also uses inequivalence and the size of the fiber under passage from orientation-preserving to all ambient isometries.

## How the certificate works

The positive ranks connect every named flag. A coloring alternating on them is therefore unique up to exchanging its two colors. In nine subgroup tables a fixed positive-rank word of odd length returns to flag zero, excluding a coloring for every marking. In the six other tables, each excluded option supplies one specific endpoint lane whose two flags have the same color. Any marking containing that option also fails.

For each positive marking the checker verifies rank-zero alternation on every named flag using its assembled endpoint. To descend to the minimized graph, it suffices to check the fiber of a single root. If equal rooted languages have different colors, one common rank word takes the first flag to the tested root, preserves language equality and preserves the color difference. Positive-rank tag tests remove all but one to three opposite-color candidates at this root. Across all 370 records, 956 additional explicit words distinguish the remaining pairs by their observed metric flag types. These words contain 8,495 rank moves in total. The longest has length 26.

The build checks that the certified markings are exactly the archived masks surviving each table's bad-option test, preserving multiplicity in the literal register. It uses the earlier checked original-selector membership and geometric development for the existence of each realized tiling. Its final axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Reproduce

Run from `formal/` in the pinned Lean 4.24.0 and mathlib environment. Supply the object directories from the checked endpoint geometry, the named archive and the three large positive releases. Paths below are the checkpoint directory names. For a new checkout substitute the corresponding local build directories, including the objects for `EndpointRootedQuotient` and `SelectedAmbientOrientation`.

```sh
python -B archive_orientation.py --output /tmp/archive-orientation.json.xz
lake env python -B archive_orientation_release.py /tmp/archive-orientation-lean --build \
  --prebuilt .one-release --prebuilt .one-work --prebuilt .archive-positive \
  --prebuilt .trivial-positive/clean/kernel --prebuilt .trivial-positive/clean/joins \
  --prebuilt .trivial-positive/p0 --prebuilt .trivial-positive/p1 \
  --prebuilt .trivial-positive/p2 --prebuilt .trivial-positive
```

The first command independently regenerates the 16,744-byte optional observation packet with SHA-256 `4657f1723039980d7881af6ed6eeefd53229a1670bf977cabbb1330bc54aa3a8`. The Lean release generates its proof terms directly from the original inputs and records their build order in `replay.modules`. The serial run used about 2.8 GiB peak resident memory when importing the geometric and archive proofs.
