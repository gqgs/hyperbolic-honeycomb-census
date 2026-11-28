# The original ordinary quotient labels

For each of the 33 original subgroup tables for the one-cap, adjacent two-cap, three-cap, and opposite-cap links, `Census.LocalQuotient.indexed_exact` reads the three site-rank words, the seven metric tags, the polygon orders, and the number of lanes directly from the original `Problem`. It identifies the 336 named site flags in each fiber with a single orbit of the actual named subgroup action. The table numbers in the four blocks are 6, 5, 6, and 16.

The generator reads the action words and ordered subgroup masks from `LocalLinkSymData.lean`. Each orbit is represented by its least flag index. Ordering those representatives gives the lane indices. For every flag, the certificate includes a subgroup element taking its representative to it. The checker tests label bounds, all five table entries, the action on each flag by every active subgroup element, and a transporter from that flag to every image of its representative. The representative table gives a preimage of every lane. These tests give both directions of the orbit criterion. The formal proof also verifies `p.n * (activeIds c m).length = 336` and returns the exact packed label read from `quotientData c j`.

`Census.LocalQuotient.marked_ordinary` applies this finite result to an actual site carrying any ordinary archive mark. It obtains an exhaustive subgroup mask from the full ambient stabilizer and finds the corresponding literal member of `EndpointRegister.suppliedTables`. It produces a bijection between geometric flag-orbit states and the lanes. Its evaluation on every physical flag is the checked packed index. The general descent in `LocalQuotientMark` needs only inclusion of the actual ambient subgroup in the selected mask for a surjective labeling. Equality of the two subgroups gives injectivity. Neither the numeric certificate nor the descent asserts that the physical rank-zero pairing has already been identified among the original chart options.

Use the original pinned Lean 4.24.0 project. Generate the archived search and link action sources according to their replay notes, and run from `formal/`:

```sh
python -B local_link_tables.py /tmp/coxeter-link
python -B local_link_symmetry.py /tmp/coxeter-link
python -B local_quotient.py --work /tmp/coxeter-quotient --sym-data /tmp/coxeter-link/LocalLinkSymData.lean
lake env python -B gallery_checkpoint.py --generated /tmp/coxeter-quotient \
  --generated /tmp/coxeter-link --build-dir /tmp/coxeter-actual-link LocalQuotientActual
```

Here `/tmp/coxeter-link` is the output directory of the two link generators containing the generated `LocalLinkSymLaws` and `LocalLinkSubLaws`. The replay checks all 33 local certificates, the subgroup census that supplies the masks, and the physical-to-original quotient theorem.

The SHA-256 of the 35 generated Lean sources concatenated in filename order is `bf22573be2b1ad8edba49481143bcbd46075754eecd4a123a910b406454275eb`. The arithmetic-to-orbit theorem `precise` reports `propext` and `Quot.sound`. The existential table wrappers use `Classical.choice`, as does the ambient geometry.
