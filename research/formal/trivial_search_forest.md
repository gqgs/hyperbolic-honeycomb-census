# Quantitative replay for p2_5

The checked theorem `Census.TrivialForest.P25.upper` bounds the length of the original marked-selector list `fullSolutions p2_5` by 31,912 under one hypothesis. Every signed clause in the concrete finite predicate `Uses` must hold on every original full selector. Neither a tree check nor a candidate count appears among its hypotheses.

The 51,845-node tree has 19,933 splits and 31,912 leaves. Each split reads one of the 30 original rows of `Tables.lean`. Every retained child adds that option to the ancestor path. Each removed option needs a negative clause whose other literals negate ancestor choices. A terminal chooses a chart in every original row. If a chart has not been chosen on the path, a signed clause must force it. A real selector contains exactly one option in each original row and has a unique marked-option mask. These two facts give the bound of one at a terminal. The positive subtree capacities add by construction in the type `Shape 30 n`.

## Replay

From the existing `formal` directory, use Python 3.10+ and the pinned Lean 4.24.0 binary. The default build compiles local finite-selector dependencies from source. It uses the bundled Lean standard library, one worker, and a one-GiB resident-memory limit.

```sh
sha256sum -c trivial_search_forest.sha256
python trivial_search_forest.py emit p25_forest.xz .p25-forest
python trivial_search_forest_build.py ../lean-4.24.0-linux/bin/lean .p25-forest
```

The checked-in archive expands into 51 random-access numeric payload pages and 43 positive-shape modules. The generator retains individual source IDs. Leaf row indices occupy the low six bits of a word. The next twenty bits hold the one-based global clause number. The remaining bits select negative supports by their positions in the actual ancestor path. The zero reference is reserved for ancestor decisions. No search process, positive solution list, installed SAT solver, or prior build directory is needed for the counting theorem.

## Binding to the RUP packet

The arithmetic tree uses 522,596 negative exclusions and 385,367 positive chart implications across 139,205 distinct global IDs. A chart that occurs in several original rows contributes multiple positive occurrences. Another 43,581 tagged positive occurrences are already decided on the path. Including these redundant mentions gives 140,620 distinct raw IDs. The original bank occupies zero-based IDs below 54,960, followed by 804,097 learned rows.

The archive encoder independently checks the exact signed literal set at every stored reference, including the distinguished conclusion, against the corresponding absolute ID in the original trimmed packet. To reproduce that comparison with a separately regenerated packet in `PACKET_DIR`, run

```sh
python trivial_search_forest.py pack "$PACKET_DIR" /tmp/p25_forest_rebuilt.xz
cmp p25_forest.xz /tmp/p25_forest_rebuilt.xz
```

`trivial_search_upper.sha256` records the three input file digests. The encoder examines positive topology, checks every projected row and produces the archive deterministically. The RUP validity proof is a separate computation.

For a separately indexed global dictionary, `P25.upper_of_global` takes its universal validity and the exact signed-mask alignment at the referenced IDs. `TrivialForest.upper_of_checked_dictionary` proves that an executable subtree comparison discharges the alignment requirement. The full signed-ID comparison has been run externally. The initial Lean alignment specimen in `trivial_search_forest_global_sample.lean` checks a full 30-row leaf at node 25024 and the exclusion of option 258 at the empty root, using absolute learned ID 57140 from the P0002 raw dictionary. That sample takes the universal validity of the 54,960 original input rows. It can be rebuilt after the P0002 RUP result by adding its proof and data dependency directories to `LEAN_PATH` and running Lean against that source. The full-table canonical alignment and all learned-row validity remain distinct proof obligations until corresponding Lean results are present.

The universe of the theorem is the one finite table of ordinary marked selectors. It makes no additional assertion about geometric correspondence or a global tiling census.
