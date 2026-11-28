# Local stars and development in the Klein ball

The finite register and the geometric quotient meet at two different constructions. A site link determines a collection of 56 placed solids. An endpoint system must then specify how copies of those stars fit together along all flags. This checkpoint constructs the first object for each of the six supplied links and proves a global criterion for the second.

## Site chart

The facets in the existing link data provide three rays $v_{ik}$, a normal and a positive height for each triangle $i$. Divide the normal's linear functional by its height to get a score $s_i$. Cramer's rule gives the three coefficients of any real vector in each ray basis. The certificate verifies that each ray of a facet scores one on its own facet and at most one on every other facet. Passing to a side neighbor preserves equality on the two shared rays and strictly lowers the score on the omitted ray. The resulting identity equates the difference of the two scores with a strictly positive constant times the omitted coefficient. Hence a vector is in cone $i$ exactly when $s_i$ attains the maximum there. A finite maximum proves coverage. [Fan certificate](SiteFan.lean)

For a point present in both cones $i$ and $j$, a positive coefficient must multiply a ray of both supporting planes. The finite gallery to $j$ crosses a side on which the omitted coefficient is zero. Its integer length strictly decreases. This proves that all representatives of the same point are identified by a chain of **side** identifications. The quotient of the separate closed cones carries the quotient of the sum topology. Finite closed-cover pasting proves that the coordinate bijection is a homeomorphism. [Seam and quotient proof](SiteChart.lean)

A rational change of homogeneous frame places each prototype corner at the origin and its three edge neighbors at $v_{ik}/24$. Lean checks the Lorentz Gram matrices and both inverse products over the integers. Positivity of time on the whole open Klein ball makes projectivization well defined. It preserves the squared distance cosine and sends the halfspace hull to the halfspace hull of the placed vertices. All 336 placements are checked, including every model vertex. [Motions](Projective.lean) · [Projective hulls](ProjectiveHull.lean) · [Placement checks](SiteSolids.lean)

Every placed solid lies in its assigned cone. Near the origin the origin and its three adjacent model vertices give a simplex inside that solid. The common open neighborhood is defined by requiring the sum of the three Cramer coefficients to be strictly less than $1/24$ for each facet. On this neighborhood the actual solid cuts out exactly its sector. A strictly separated ray distinguishes every pair of solids. Each case has 8 tetrahedra, 24 truncated tetrahedra and 24 truncated octahedra. The chart contains the segment from the origin to every adjacent site with the far endpoint excluded, and that site's squared distance cosine from the origin is 64. [Actual local chart](ActualStar.lean) · [Adjacent sites](SiteEdgeMetric.lean)

For the entire 56 solids, a pair of cones supplies an affine separator given by their score difference. At any common point the difference vanishes. For a finite vertex set, intersecting its hull with a maximizing plane gives the hull of just the maximizing vertices. The proof bounds a multiple of the separator using a finite collection of ratios. A second integer certificate identifies every transformed vertex by a common homogeneous coordinate and tests that every maximizing vertex of the first solid belongs to the second. The two solids therefore meet in an exposed proper face of each. This tests all 1,540 unordered pairs per link, including contacts only at the site. [Exposed faces](FaceReality.lean) · [Homogeneous coordinate tables](face_cases.py)

The generator also counts the distinct common model vertices of every pair by reducing homogeneous integer coordinates to primitive form. Run `python face_cases.py --contacts` from this directory. Each star has 547 distinct model vertices across its 56 solids. These histogram values are an exact Python cross-check. The Lean theorems certify the shared-face property.

| Site link | One common vertex | Two | Three | Four | Six |
|---|---:|---:|---:|---:|---:|
| One cap | 1,222 | 234 | 24 | 12 | 48 |
| Two adjacent caps | 1,227 | 229 | 24 | 12 | 48 |
| Three caps | 1,231 | 225 | 24 | 12 | 48 |
| Two opposite caps | 1,228 | 228 | 24 | 12 | 48 |
| Unrotated Waterman | 1,216 | 240 | 24 | 12 | 48 |
| Four alternating caps | 1,234 | 222 | 24 | 12 | 48 |

## Global theorem

Let $p:E\to H^3$ be a local homeomorphism into the concrete Klein model. Assume that $E$ is Hausdorff and that it has a compact subset $K$ with the following property. Each point of $E$ is the image of a point of $K$ under a homeomorphism of $E$ commuting with $p$ up to an actual hyperbolic motion. Then $p$ is a covering. If $E$ is also preconnected and has a chosen point, $p$ itself is a homeomorphism onto the whole ball. The Lean equality `globalKlein_apply` identifies the underlying function explicitly. [Klein development theorem](KleinDevelopment.lean)

* A finite open cover of $K$ gives one positive radius of continuous inverse branches in target **coordinate** balls. Compactness is used upstairs. [Compact branches](CompactBranches.lean)
* Near any target point choose a connected open neighborhood in which all pairwise squared distance cosines are smaller than $1+R^2$. Joint continuity provides this neighborhood. The explicit Klein inequality `coordinateBound` puts such pairs in a coordinate ball of radius $R$. An ambient motion preserves the cosine and transports an inverse branch through any desired preimage point. This permits arbitrary ambient motions, including the projective translations that distort Euclidean coordinate distances.
* Branches over a connected neighborhood that agree at one point coincide. Local injectivity and Hausdorff separation make their coincidence set open and closed. Each branch is an open embedding. Their union is the full inverse image, homeomorphic to the neighborhood times its discrete fiber. The simply connected, locally path-connected target then has one sheet for a preconnected nonempty source. [Even covering](BranchDevelopment.lean) · [Single sheet](Covering.lean)

The metric identities at a site use the original Klein coordinates on each piece. An intrinsic path metric on an arbitrary glued flag space has yet to be constructed. The covering proof uses the Hausdorff topology upstairs and the distance cosine downstairs.

## Remaining correspondence

The six explicit local charts include the opposite-cap case. The Waterman and alternating four-cap examples have global realizations in Lean. The opposite-cap search is empty on all sixteen supplied subgroup tables. The general flag construction supplies a Hausdorff source, a developing map, compact representatives and equivariance under explicit prototype and point-star hypotheses. Checking those hypotheses for the other accepted records and proving the reverse geometric encoding remain open. [Waterman realization](waterman_development.md) · [Four-cap realization](four_cap_development.md) · [General endpoint reduction](endpoint_development.md)
