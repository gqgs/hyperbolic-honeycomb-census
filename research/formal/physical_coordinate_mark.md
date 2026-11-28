# Recovering all three site ranks from Cartesian face sets

`GeometricCoordinateMark.markOfCoordinates` is declared as `Census.Geometry.Recovery.SiteSphere.FanRecognition.markOfCoordinates`. It takes a graph on 336 flags, a coordinate triple for each row, a dot-preserving injective frame, and equality of the unordered coordinate-face sets with an actual site. Its result is a bijection from the physical flags to the graph that intertwines all three site-fixing rank changes and preserves each of the seven metric types.

The check permits any ordering of an actual triangle. The radial coordinate map is injective on the fixed metric shell. Three ordered tips and their site determine the placed solid. At the facet rank, keeping the first two ordered tips and changing the third determines the unique neighboring flag, by the two-owner theorem for the shared physical facet. These facts give the rank changes for a physical flag chosen for each row. Connectivity makes this map surjective, and the independently proved site-flag count makes it bijective. Equality of the nine entries in the measured Gram matrix determines the seven-valued type.

The theorem explicitly requires ground checks for the proposed rows, including face membership, their three pairwise distinct coordinates, the rank changes, and the Gram entries. Its conclusion concerns the three ranks fixing the site. Recovering the fourth rank on the quotient and showing that the recovered selector belongs to the supplied list are separate obligations.

With the pinned project environment, run from `formal/`:

```sh
lake env python -B gallery_checkpoint.py --build-dir /tmp/coxeter-coordinate-mark GeometricCoordinateMark
```

The axiom report lists `propext`, `Classical.choice`, and `Quot.sound`.

## The original six flag graphs

`LocalLinkTables.rows` checks all 2,016 rows in the six original 336-flag tables. It verifies the source face and all three ordered corners, the Gram entries and each rank change. `ArchiveLink.mark_of_class` applies these checks to a specified coordinate class. `ArchiveLink.actual_mark` provides the resulting typed marking at every site of an arbitrary eligible tiling. The selected index is intrinsic by `ArchiveLink.unique_class`.

After generating the coordinate search and archive certificates as in [the six-class replay](local_fan_archive.md), run from `formal/`:

```sh
python -B local_link_tables.py /tmp/coxeter-local-rows
lake env python -B gallery_checkpoint.py --generated /tmp/coxeter-local \
  --generated /tmp/coxeter-local-rows --build-dir /tmp/coxeter-original-marks GeometricOriginalLocalMarks
```

The generic coordinate marking's transitive source digest is `9861052dc3065a42ed6051a5ff468af0f1d83db1508ef5186e577dafa238fac9`. The 35-target physical recognition digest is `58c80c0e82d08c9237bf7492483fc4b79894497787732e64aa69fb431699c704`.
