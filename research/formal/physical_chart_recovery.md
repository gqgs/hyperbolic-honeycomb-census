# Recovering an original selector from physical charts

`SelectorRecovery.LocalLabels.presentation` takes an eligible tiling, an original supplied table and a surjective labeling of its actual full-symmetry flag states by that table's indices. The labeling preserves the three site ranks, the seven-valued type and polygon order. The theorem assumes the ordinary table row layout and cleanliness of inactive endpoint lanes. An unordered list of distinct original options must cover every table state exactly once and agree with the actual endpoint action on all its active entries.

Under those hypotheses `LocalLabels.selection` constructs a member of `fullSolutions p` in the original row order, preserving the chosen options up to permutation. Its packed action is the original physical endpoint on every lane. The endpoint involution, two commuting squares, metric observation and prescribed polygon closure follow from the actual flag machine. `LocalLabels.presentation` then proves ambient congruence of the eligible tiling to the developed original presentation by equality of all rooted observations. The labeling may merge actual states.

The conclusion includes global congruence. The outstanding geometric work is to produce the original labels and compatible option coverage from each actual site and its complete physical edge fans. The original archive markings and their independently constructed developments already exist.

```sh
cd research/coxeter-generalization/formal
lake env python -B gallery_checkpoint.py --build-dir /tmp/coxeter-cover GeometricChartCoverRecovery
```

Both exported theorems report only `propext`, `Classical.choice`, and `Quot.sound`.
