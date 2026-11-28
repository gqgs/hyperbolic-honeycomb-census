# Alternating four-cap development

The six explicit reflections generate a vertex-transitive, locally finite tiling of the entire curvature −1 Klein ball. Its common edge length is arcosh(8), and every vertex belongs to eight tetrahedra, 24 truncated tetrahedra and 24 truncated octahedra. Lean proves that this tiling and the unrotated Waterman tiling define distinct elements of the quotient by **all** ambient isometries. [Four-cap tiling](FourCapTiling.lean) · [Inequivalence](FourCapInequivalence.lean)

## The chamber and the whole cell family

In the stored coordinates the Klein ball is $7x\cdot x<1$. In order, the six inward affine forms defining the chamber are

```text
3 − 7x − 4y − 4z,    3 − 9x,    3 − 6x − 6y + 3z,
3y + 3z,              3x − 3y,   3y − 3z.
```

The integer homogeneous reflection matrices have Lorentz similitude factor 81. They fix the corresponding zero walls and preserve the squared distance cosine. A positive quadratic identity in the six gaps proves $x\cdot x\le 5/36$ on the chamber. The scaled squared radius is at most 35/36. The chamber is compact and connected and has exactly eight extreme points. [Matrices and equations](FourCapChamber.lean) · [Extreme points](FourCapChamberVertices.lean)

| Active walls | Order of incident reflection group | Nearest origin-orbit sites | Cell or lower-dimensional hull |
|---|---:|---:|---|
| 012 | 24 | 24 | Truncated octahedron |
| 015 | 8 | 4 | Two-dimensional |
| 024 | 24 | 12 | Truncated tetrahedron |
| 045 | 24 | 4 | Tetrahedron |
| 123 | 24 | 12 | Truncated tetrahedron |
| 135 | 8 | 2 | Segment |
| 234 | 24 | 4 | Tetrahedron |
| 345 | 24 | 1 | Origin |

The source is a quotient of copies of the closed chamber indexed by actual group elements. Two copies of a point are identified precisely when their labels differ by an element of its wall-generated residue. In each corner table, integer multiplication verifies the group transitions, and a shortening word with a signed pullback proves uniqueness of a chamber representative. A strictly decreasing energy and finiteness supply a whole open neighborhood from the incident copies. These local facts give a Hausdorff source and a local homeomorphism. The source is connected and has compact representatives. The covering theorem for the simply connected Klein ball then gives a homeomorphism with exactly the prescribed developing map. In particular, all global coincidences and local finiteness of the developed chambers follow. [Quotient](ChamberQuotient.lean) · [General development](ChamberDevelopment.lean) · [Four-cap application](FourCapDevelopment.lean) · [Exact residue orders](ResidueFanOrders.lean)

A compact-distance-sublevel argument and strict improvement across a violated mirror identify the **entire** nearest-site set at every chamber point. Exactly five corner orbits give three-dimensional cells. Fourteen tetrahedral regions cover the compact chamber, and a positive homogeneous combination places each region inside its specified prototype. For two empty-sphere cells their intersection equals the hull of their common nearest sites. A separating linear form gives the supporting face for both full-dimensional cells. An orbit site lies in such a hull exactly when it is one of its nearest sites. This makes it possible to recognize every cell through the origin, including translates with an initially unrelated label. Spatial inversion identifies the chamber convention (four patched octants of sign product +1) with the archived site fan (product −1). [Nearest sites](FourCapNearest.lean) · [Fourteen regions](FourCapChamberCover.lean) · [Primal containment](FourCapPrimalCoverage.lean) · [Exposed common faces](DelaunayIntersection.lean)

The origin stabilizer gives orbits of sizes 24, 12, 4, 12 and 4 on the five full-dimensional prototypes in the table order. Their 56 cells are distinct. Every model vertex is geometric, the set of geometric vertices is exactly the orbit of the origin, and incidences at an arbitrary site follow by moving the origin there. The four-cap orbit contains a pair of sites with distance cosine 457/9. All Waterman site pairs have integral distance cosine. This obstruction allows both determinant signs. [Root solids](FourCapPrimal.lean) · [Site inventory](FourCapTiling.lean) · [Pair certificate](FourCapPairObstruction.lean)

## Full symmetry and marking

The embedded tiling determines its 30 neighbors at the origin. A symmetry fixing the origin preserves their inner products. Three ordered orthogonal basis directions together with their products against a fourth marked direction leave only the 24 passive-mirror actions. An origin-fixing ambient isometry is determined by its action on those three basis points. The full stabilizer consequently has order 24. Moving an arbitrary image of the origin back by a gallery word proves that the six reflections generate the **full** ambient symmetry group of this cell family. [Neighbor recognition](FourCapNeighbors.lean) · [Basis test](FourCapBasisTest.lean) · [Stabilizer and full group](FourCapFullStabilizer.lean)

The 336 ordered root flags split into 14 markings of 24 flags each. `FourCap.geometricFlagIndex` is an equivalence between the orbits of physical flags under the full ambient group and `Fin 14`. `physicalState` computes it on each of the 336 root representatives. The supplied `p5_0` choice `[0,1,2]` assembles to the identity endpoint on its 14 states. Each of the 30 root-edge directions has an actual global symmetry interchanging the endpoints and preserving every incident cell individually. [Registered marking](FourCapPrimalRegister.lean) · [Edge reflections](FourCapPrimalEndpoint.lean) · [Physical flag equivalence](FourCapPrimalFlagOrbits.lean)

## Proof boundary and replay

`Geometry.Classes` has at least two elements. The full abstract Coxeter presentation is unnecessary for the four-cap theorem, which uses the six concrete permutations. The source homeomorphism restricts to a metric-preserving motion on each chamber. The construction makes no historical priority determination. The catalogue evidence and specialist-review questions remain in the paper package. [Classes](FourCapInequivalence.lean) · [Source provenance](../paper/README.md#source-provenance)

Run the commands in the [formal build instructions](README.md#reproduce). The release driver regenerates the finite witnesses, checks the generated data, compiles the new modules, prints the axioms of the headline declarations and runs the existing register executable. For a focused independent replay of the residue tables, run `python -B four_cap_residue.py --check` in this directory. It reproduces all 160 transition and descent rows by rational breadth-first search.
