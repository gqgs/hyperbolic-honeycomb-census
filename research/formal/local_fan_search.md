# Exact search by partial spherical vertex fans

Normalize a chosen tetrahedral triangle to the three permutations of (1,2,2) on the sphere of radius three. The new search fills a directed boundary edge by the complete list of positive-side third points compatible with the three native Gram profiles. At each vertex its partial corner multiplicities must fit one of the five full physical fan patterns. The type inventories bound partial face counts by 8, 24 and 24.

In the forward traversal these rules visit 1,166 patches. The finite proof contains 3,854 nodes, including 2,433 fan rejections and 255 inventory rejections. Each cut lists its distinct face witnesses. There are 285 directed wall rules on 732 candidate faces and 523 named points. The search gives 35 complete coordinate fillings, all of size 56. The reversed traversal visits 1,029 patches and gives the same 35 coordinate face sets. Neither traversal prunes by supporting planes, a 30-vertex cap, or an endpoint-register answer. The generator checks the comparison with the six cap models only after completion.

`LocalFanTrace.Packet.classified` proves that every set of candidate faces satisfying the elementary wall, inventory, and partial fan constraints and containing the root must contain one of the 35 target masks. Its axiom report contains `propext` and `Quot.sound`. `faces_ok`, `walls_ok`, and `targets_size` independently bind the certificate to explicit integer coordinates with scale 11,475, the complete metric continuation profiles across the tested walls, and 56 distinct IDs in each target. The 732 unordered triangle rows are distinguished by the exact integer sum over their three vertices of $(X+10^5Y+10^{10}Z)^3$, with an explicit checked inverse for the 732 values. The positive determinant records the oriented side of each face.

The numerical proof has three geometric inputs. Around each actual link vertex, the five true fan bounds hold for any partial list of distinct incident triangles. A fixed oriented boundary wall leaves a unique third point for each allowed native Gram profile. Distinct occupied coordinate triangles contribute to the physical 8/24/24 inventory. `GeometricLocalFanWall` and `GeometricLocalFanMetric` prove the signed real continuation and the realization of the numerical dictionary. The transfer theorem `VertexFan.Trace.model` discharges the inventory and partial-fan fields for any actually occupied subfamily. `FanRecognition.wall_real` discharges the wall field using the original Gram table. `VertexFan.Trace.target_rows_eq` turns 56 distinct occupied rows into a bijection with all actual material cell owners at the site. Consequently `FanRecognition.actual_anchored` proves equality of the actual unordered triangle-coordinate sets with one target for **every** tetrahedral root flag in every eligible tiling. `FanRecognition.actual_link` proves such a tetrahedral root exists at every site. The geometric theorems report only `propext`, `Classical.choice`, and `Quot.sound`.

After installing pinned Lean 4.24.0 and mathlib, run from `research/coxeter-generalization`:

```sh
python -B local_fan_trace.py --lean-dir /tmp/coxeter-local
python -B local_fan_trace.py --reverse
(cd formal && lake env python -B local_fan_replay.py --work /tmp/coxeter-local --resume)
(cd formal && lake env python -B ../local_fan_metric.py --work /tmp/coxeter-local)
(cd formal && lake env python -B gallery_checkpoint.py --generated /tmp/coxeter-local \
  --build-dir /tmp/coxeter-actual-link GeometricLocalFanRecognition)
```

The final search source closure is `be5a0682866604290abcdcdec0165fffc6e2fc93ccc6fa7233973977e8d58a92`. The metric generator's source digest is `694492a73cdaa4813cbbfe866c73bb5f31bf202799a2a6644782faffaac0a140`. These hashes identify the source replay recorded here. All forced branches and cuts are checked by ordinary Lean kernel reduction. [Physical corner fan proof](actual_vertex_fans.md)
