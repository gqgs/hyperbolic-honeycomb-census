# Six round links at the Waterman edge length

At $\cosh\ell=8$, there are exactly six isometry classes of embedded face-to-face round spherical links with the following inventory: eight tetrahedral link triangles $T=(3,3,3)$, 24 truncated-tetrahedral triangles $U=(3,6,6)$ and 24 truncated-octahedral triangles $V=(4,6,6)$. Side labels denote the face orders of the three-dimensional cells. Of the 28 aggregate fan histograms, six occur and 22 are impossible. Isometries may reverse orientation.

Five of the six have certified vertex-transitive global realizations in curvature $-1$. The unrotated and four-cap cases have reflection constructions, and three further cases admit exact facet pairings. The two-opposite-cap link has both a finite-quotient counting obstruction and a local obstruction that also covers nonperiodic realizations. [Extension counts and local obstruction](global_extension_counts.md) [Global constructions and obstruction](global_link_realizations.md) The local count concerns this scale, palette, inventory, and the ordinary single-cover spherical link of a convex geodesic cellulation. [Waterman identification](waterman_link.md) · [Catalogue entry](https://bendwavy.org/klitzing/incmats/2nTut+nToe+2nTet.htm)

| Caps rotated | Fan histogram $(A,B,C,D,E)$ | Completions in the fixed frame | Global realization established here |
|---|---|---:|---|
| None | $(24,0,0,0,6)$ | 1 | Waterman |
| One | $(21,3,0,3,3)$ | 8 | Exact facet pairing |
| Two, opposite octants | $(18,6,0,6,0)$ | 4 | All-opposite-cap realization excluded |
| Two, sharing one axis | $(18,6,1,4,1)$ | 12 | Exact facet pairing |
| Three | $(15,9,3,3,0)$ | 8 | Exact facet pairing |
| Four, alternating octants | $(12,12,6,0,0)$ | 2 | Compact Coxeter chamber below |

In the fixed frame the vertices of a distinguished $T$ tile occupy the three permutations of $(1,2,2)$. The 35 completions are distinct coordinate face sets. Comparing entire face sets in all choices of root tile and vertex order gives the six isometry classes in the table. In particular a histogram happens to distinguish each of the six classes in this inventory. [Complete enumerator](exact_link_enumeration.py)

## The seven-octant component and the singleton

Use directions of Euclidean norm 3. Side labels $3,4,6$ have respective endpoint dot products $8,7,6$. Each $T$ tile and its three flanking $U$ tiles determine an orthogonal triple, the three $U$ apices. In the positive octant these are the positive coordinate axes of length 3. The $T$ corners are the permutations of $(1,2,2)$. A type-A connection to another $T$ reflects this patch across an octant plane. A B vertex occurs on a $T$ and is the apex of one $U$. Types C, D and E occur off $T$ and are apices of two, three and four $U$ tiles respectively. [Fan table and propagation lemma](waterman_link.md)

With $b=3$, a connected component containing all eight $T$ tiles would force the original Waterman shell and $b=0$. Otherwise each component consumes at least three unpaired tetrahedral corners by the cube cut bound, and at most $2b=6$ are available in total. Equality leaves two components of sizes seven and one. Choose the missing octant of the large component to be positive. Its seven forced patches already use all six axial vertices, three as $U$ apices three times and three as apices four times. These must be the six vertices off $T$. This excludes $(21,3,1,1,4)$ immediately: a C vertex only has two such incidences.

The singleton's three apices must be among the axial six or the 21 corners of the seven $T$ tiles. Its own corners are distinct from its own apices. A coordinate axis is perpendicular to none of those 21 corners, as all three coordinates of each corner are nonzero. Thus the singleton's apices are either all axial or all nonaxial. An all-axial frame supplies the missing Waterman octant and gives $b=0$. In a nonaxial frame the three apices must all be B vertices. The nine internal cube edges of the seven-tile component are all paired A–A, as the six unused connections already exhaust the two component boundaries. The only available $T$ corners are therefore
\[
 (-1,2,2),\qquad(2,-1,2),\qquad(2,2,-1).
\]
They are mutually perpendicular. The half-turn $R(v)=2(v_1+v_2+v_3)(1,1,1)/3-v$ sends the three positive axes to exactly these directed apices. A directed triple determines the entire $T$ and its three $U$ flanks, up to permutations preserving the patch. The singleton corners are consequently the permutations of $(7,4,4)/3$. The construction below verifies that the adjoining $V$ faces fit and give $(21,3,0,3,3)$.

## Exact construction by rotating hexagonal patches

For a sign vector $s\in\{\pm1\}^3$, take the ten Waterman faces whose vertices all satisfy $s\cdot v\ge3$. These form a disk with one $T$, three $U$ and six $V$ triangles. Its boundary has six geodesic edges and lies vertexwise on $s\cdot v=3$. Rotate the disk by the orthogonal half-turn
\[
 R_s(v)=\tfrac23(s\cdot v)s-v .
\]
It permutes the boundary edges, and can be applied simultaneously on caps with disjoint face interiors. The verifier tries all 256 subsets of octants. The 35 selections with pairwise face-disjoint caps fall into six signed-permutation classes. For each class it constructs all 56 face triples explicitly. Every face plane has positive support number and every other vertex lies strictly on the origin side. The faces therefore exhaust the boundary of the convex hull: 30 vertices allow at most $2V-4=56$ facets. The origin lies strictly inside every facet halfspace. Radial projection gives a round, once-covered sphere. The verifier counts the five corner types directly on these triangles. [Exact cap constructions](octant_regluings.py)

## Why an exhaustive search can use supporting planes

The input is a spherical tiling. To avoid assuming that its chord triangles triangulate a convex hull, we first prove this consequence of their metrics.

Let $a,b$ be adjacent radius-three vectors with $a\cdot b=g$. Suppose $c$ is the third vertex on the positive side of their great circle, with $a\cdot c=h$, $b\cdot c=k$. The linear form taking value 1 at $a,b,c$ is
\[
 L_c(x)=\frac{(a+b)\cdot x}{9+g}
       +\frac{9+g-h-k}{(9+g)\det(a,b,c)}(a\times b)\cdot x .
\]
For every permutation of each allowed triple of side products $(8,8,8),(6,6,8),(6,6,7)$ one has $9+g-h-k>0$. For any allowed next vertex $d$ on the other side, the second term in $L_c(d)$ is strictly negative and the first is less than 1 by the same inequality for $d$. Thus $L_c(d)<1$ at **every** possible adjoining pair, independent of the corner fans.

On each cone over a spherical tile take the linear form of its three vertices. These forms agree on shared cone faces and give a continuous homogeneous function on $\mathbb R^3$. Across each shared face the function bends strictly convexly, by the inequality just proved. On a generic straight line its successive slopes therefore increase at crossings. Continuity extends convexity to all lines. The form from one tile is a support from below, strictly below at vertices outside the tile: a segment from a generic interior point of its cone to such a vertex crosses its first wall transversely before its endpoint, with a strict slope increase. Consequently **every chord triangle is a strict supporting facet against all the other vertices**. This is the geometric pruning lemma used in the search.

## Exhaustion and identification of the six links

Start with the fixed $T$. Select an exposed directed edge $ab$ and attach its opposite face. For each of the three triangle types and every assignment of the remaining side products, the third point on the prescribed side has the unique value
\[
 c=\frac{(9h-gk)a+(9k-gh)b+\delta(a\times b)}{81-g^2},
 \qquad \delta=\sqrt{729+2ghk-9(g^2+h^2+k^2)}.
\]
Here the edge orientation is chosen so $\det(a,b,c)>0$. The positive roots are $5,9,12$ for $T,U,V$. Thus **all** developments from the initial frame have rational coordinates. The code stores reduced homogeneous integer tuples throughout.

The search discards a proposed face only if its type inventory is exhausted, it reuses an occupied directed edge, it requires a 31st distinct vertex, or a strict supporting-plane inequality fails. The bound 30 follows from Euler and $3F=2E$ at $F=56$. None of these tests depends on the list of possible A–E fans, a Waterman shell, octant components or the cap constructions. A completion must fill any selected boundary edge, and the three-product formula tries all its choices. Induction on the number of filled faces therefore includes every compatible embedded link. A closed patch with no boundary already occupies the whole sphere in any valid completion. Depth is bounded by 56 and there is no time or state cutoff.

At each leaf the verifier checks the inventory, all edge pairings and the corner counts. The 56 distinct supporting faces on 30 vertices are the complete boundary of the convex hull, as above. The usual boundary order visits 1,966 states. Reversing the boundary tie order visits 2,141. Both produce precisely the same 35 coordinate face sets. Separately, select each $T$ of each cap construction as an anchor, and map each ordering of its vertices to the fixed root. Inverting its $3\times3$ coordinate matrix $2J-I$ identifies every vertex and triangle in rational arithmetic. Exact set equality with the enumeration accounts for every fixed-frame completion. Histograms distinguish the six rows up to full spherical isometry. [Enumeration and frame comparison](exact_link_enumeration.py)

## A global realization for four alternating caps

Rotate the four caps with $s_1s_2s_3=1$. The final vertex set has three orbits under coordinate permutations and even sign changes. In the sector $p_1\ge p_2\ge |p_3|$ their representatives are
\[
 (7,4,4)/3,\quad (3,0,0),\quad (2,2,-1).
\]
Let $O=(0,0,0,1)$ in the $+++-$ hyperboloid. For each link direction $v$ the active unit normal is $(v,\sqrt7)/\sqrt2$; reflection sends $O$ to $(\sqrt7\,v,8)$. Intersect the corresponding halfspaces with the sector. The three representatives maximize the support functional in their own orbits for all directions in the sector. It suffices to check its three extreme rays $(1,0,0),(1,1,1),(1,1,-1)$, and the verifier tests them against every orbit site. Append three inactive unit normals $(w,0)/\sqrt2$ with $w=(0,-1,-1),(-1,1,0),(0,-1,1)$, in that order. The six-wall Gram matrix scaled by two is
\[
\begin{pmatrix}
 2&0&-1&-8/3&-1&0\\
 0&2&-1&0&-3&0\\
 -1&-1&2&-1&0&-3\\
 -8/3&0&-1&2&-1&0\\
 -1&-3&0&-1&2&-1\\
 0&0&-3&0&-1&2
\end{pmatrix}.
\]

Write the Klein point as $\sqrt7\,r$. The unfolded polar constraints include $\pm3r_i\le1$, bounding the polytope. The folded chamber consequently is bounded in the affine chart as well. Intersect all independent triples of its six boundary planes and test all inequalities. This gives eight simple corners and four corners on each face. The maximum squared Klein radius is $35/36$, so the entire chamber is material and compact. The only meeting dihedral angles are $\pi/2$ and $\pi/3$. Its reflections therefore give a cocompact group with this chamber as fundamental domain. [Exact six-wall certificate](four_cap_chamber.py) · [Lee–Marquis, Theorem 3.1](https://arxiv.org/pdf/2109.06758)

Use the orbit of $O$ as the site set. The [folding proof](audit.md) identifies all nearest sites at a chamber corner with its finite stabilizer orbit. It proves that the full star through $O$ is exhausted by translating those corner hulls under the seed stabilizer. Passing to a torsion-free orientation-preserving finite-index subgroup supplies the hypotheses of DeBlois's cocompact Delaunay theorem, giving locally finite, face-to-face global coverage. [DeBlois, Corollary 6.25](https://arxiv.org/pdf/1308.4899)

The verifier computes the corner orbits by rational Lorentz reflections, enumerates the actual supporting facets of the nondegenerate hulls, checks their edges all have distance cosine 8, and checks each convex polygon's exact regular interior angles. The base chamber contributes two tetrahedral, two truncated-tetrahedral and one truncated-octahedral hull. The full star contains 8, 24 and 24 cells respectively, and its set of 56 direction triples equals the four-cap construction **coordinate by coordinate**. The group acts transitively on the site vertices and each cell stabilizer acts transitively on its sites. The resulting uniform honeycomb is distinct from the Waterman one by its vertex link. Its historical or catalogue priority has not been established.

In the other four links, only two or three of the six distinct bisectors of sides labeled 3 preserve the entire link. Thus the all-short-edge reflection argument used for these two Coxeter realizations does not directly apply to them. The [facet-pairing and counting certificates](global_link_realizations.md) resolve vertex-transitive realizability for those four links.

## Reproduce

Run from the research directory with assertions enabled. The spherical construction and enumeration use the Python standard library. The finite-cell hull checks in the global certificate reuse the previous SymPy verifier.

~~~sh
python octant_regluings.py
python exact_link_enumeration.py --histograms
python exact_link_enumeration.py --reverse
python four_cap_chamber.py
~~~
