# Two global classes forced by their physical links

In the fixed eligible family, one site with the unrotated Waterman link determines the whole tiling up to ambient isometry. A site with the alternating four-cap link also determines the whole tiling. `ForcedPhysical.waterman` and `ForcedPhysical.alternating` identify the targets with the developed `p4_0` and `p5_0` original examples, respectively. `ForcedPhysical.named_waterman_class` and `ForcedPhysical.named_alternating_class` recover the corresponding local class at every site of each named example. `waterman_lattice_of_class` also places the former in the class of the independent Waterman lattice family.

The seven metric tags distinguish the seven Waterman states. The fourteen alternating states are distinguished by observations along the two rank words `23` and `323`, with ranks numbered 0–3. The endpoint rank commutes with ranks 2 and 3 and preserves the tag, so both endpoints of any actual flag have the same projected state in the named system. Together with the three site ranks this recovers all four observations after every word. The rooted physical congruence theorem then gives a single ambient motion carrying the whole tiling. No prior choice of global vertex stabilizer or orientation enters this argument.

From `formal/`, after generating the two local input packages documented in [physical coordinate marking](physical_coordinate_mark.md), run

```sh
python -B local_link_forced.py --check
lake env python -B gallery_checkpoint.py --generated /tmp/coxeter-local \
  --generated /tmp/coxeter-local-rows --build-dir /tmp/coxeter-actual-link ForcedPhysicalStates
```

The checked geometric declarations use `propext`, `Classical.choice` and `Quot.sound`. These two uniqueness conclusions use the stated eligible family, including vertex transitivity. They do not impose any additional restriction on the size of the vertex stabilizer.
