# Proof guide

[Paper](../paper/main.pdf) · [Build instructions](../README.md) · [Source comparison](review.md)

The Lean source and the written paper give two proofs of the finite split. The formal proof uses different estimates for short and long blocks. The written proof uses one radial comparison and proves a positive gain of \(1/100\) times the weighted path length.

The local angle proof in [AngleBound.lean](../lean/AngleBound.lean) comes from an earlier AI-assisted stage of this project. It is part of the proof development. See [source comparison](review.md) for its provenance.

## The split and the CAT(0) inequality

1. [Cycle.lean](../formal/Cycle.lean) defines `BoundaryOrder` by cyclic runs cut out by strict linear half-spaces. `Hard` is the strict exceptional inequality. The indices come from `Fin n`, so repeated values are counted separately. The first and last cap endpoints for a split starting at index \(i\) are \(i+m\) and \(i-1\).
2. [Polygon.lean](../lean/Polygon.lean) defines `energy` and `lowerSum`, corresponding to the paper’s \(\mathcal B\) and \(\mathcal G\). Its crossing test puts a tie in the first class. [OddComplements.lean](../formal/OddComplements.lean) proves `balanced_split` with both quantities nonnegative, and `planar_witness` for arbitrary boundary-ordered polygons. The Crofton interpretation and comparison with the line integrals are separate arguments in Sections 2 and 5.
3. [TomarGraph.lean](../lean/TomarGraph.lean) defines the complement as a simple graph and proves the unordered edge count. [CyclicMass.lean](../lean/CyclicMass.lean) defines the exceptional weight \(1/(2m+3)\) and the common weight \((m+1)/(m(2m+3))\) elsewhere. [TomarTransfer.lean](../lean/TomarTransfer.lean) uses twice the supremum of the ordered double sum. Compactness of the probability simplex identifies this with the paper’s maximum.
4. [Full.lean](../majorization/src/Full.lean) obtains its own [polygonal majorant](../majorization/src/CapsetPaper/PartII/Maj/Main.lean). The input [CAT(0) definition](../majorization/src/CapsetPaper/Metric/CAT0.lean) uses geodesics and the midpoint inequality. [CAT0Comparison.lean](../majorization/src/CapsetPaper/Metric/Proof/CAT0Comparison.lean) proves equivalence to Euclidean triangle comparison. Completeness and injectivity are unnecessary. The declaration `comparison_odd_complement` takes the comparison definition directly.
5. [Rigidity.lean](../lean/Rigidity.lean) classifies equality for nonconstant lists and quantifies over all maximizing probability vectors. The [arc and mass predicates](../lean/RigidityData.lean) specify the three distances at the actual scale. [RigidityExample.lean](../lean/RigidityExample.lean) constructs a planar example at each positive scale. [RigidityStrict.lean](../lean/RigidityStrict.lean) covers injective lists and the line.

## Stability on prescribed blocks

[ExactBlocks.lean](../lean/ExactBlocks.lean) proves the max-min formula of Section 7.3. For every \(m\ge2\) and \(t\ge0\), its first conclusion bounds **every** normalized list on two consecutive constant blocks of length \(m\) and one singleton, in an arbitrary metric space. Its second conclusion exhibits a normalized Euclidean list of deficit at most \(t\) whose error cannot be reduced below that bound by any cyclic shift.

* [Stability.lean](../lean/Stability.lean) proves the homogeneous perturbation and the two class-average inequalities. The proof treats vanishing gap separately. [ThreeBlocks.lean](../lean/ThreeBlocks.lean) derives the three-class quadratic inequality from the original capacity for constant blocks.
* [Sites.lean](../lean/Sites.lean) expresses the deficit as a sum of two squares. [SitePlane.lean](../lean/SitePlane.lean) realizes the metric triangle in the plane and maximizes over all index probabilities. [SharpLaw.lean](../lean/SharpLaw.lean) gives an example through \(t_0/4\) in which one pair alone witnesses the error against all shifts.
* [ArcProfile.lean](../lean/ArcProfile.lean) and [ArcAttainment.lean](../lean/ArcAttainment.lean) prove the complete upper bound and planar attainment, including coinciding sites. [ArcRotation.lean](../lean/ArcRotation.lean) defines `Fits` as an entrywise absolute-error bound on all pairs. Its `aligned_minimal` accounts for competing shifts. The final theorem `OddCycle.Stability.exact_blocks` uses exactly the displayed formula, after proving its equivalence to the piecewise expression.

The unrestricted results in Theorems 8 and 12 use additional geometric arguments. In particular the formal calculation does not prove the localization, the cost of moving a point, the transition, or the classification of nearly sharp lists. The results in Section 9 for arbitrary orders and multiplicities on three sites are also hand proofs.

## Prescribed splits and other boundaries

[SharpSplit.lean](../lean/SharpSplit.lean) checks the angle criterion on open edges. [FixedDepth.lean](../lean/FixedDepth.lean) proves the exact nonnegativity threshold at each size. [SharpDepth.lean](../lean/SharpDepth.lean) proves the best uniform nonnegative gain coefficient. The written proof also gives the optimal **size-dependent** coefficient above threshold. The two examples distinguishing angle tests in Section 10 and this coefficient are outside the formal claims.

The spectral and rectangular rank inputs in Section 11 are external. No part of that corollary is certified by the geometric build.

## What the tests do

| Test | Evidence |
|---|---|
| [Lean checker](../check.py) | [Transcript](lean.log) with the active source hashes and kernel axiom reports. Rebuilds local dependencies in order and jointly imports the [roots](../roots.json). |
| [Radial and localization calculations](geometry.py) | [Exact rational output](geometry.log) for all eight endpoint quartics, cleared identities, numerical margins and the two size regimes. The affine corner checks at selected sizes supplement the proof. |
| [Stability](stability.py) | [Output](stability.log) from exact mass and Gram identities at 301 sizes, followed by 30 planar examples with 130-digit decimal arithmetic. The code recomputes distances, tests the restricted quadratic form, solves for the maximizing masses and compares the entire table with Theorem 12 using the measured deficit. It also checks the rounded coordinates in Figure 4. |
| [Three-site arrangements](three_sites.py) | [Output](three_sites.log) from exact checks of the two jumps, all intermediate multiplicities through \(m=302\), 452,720 comparisons of cuts, 2,216,353 checks of the last integer inequality and 293,412 alternative words on 7 to 13 vertices up to renaming sites. The examples are tested against all shifts through \(m=100\). |

The archived run compiled 138 local proof modules, supplied 43 missing Mathlib modules from the pinned source and rechecked 103 distinct declarations together. All 376 axiom reports contain only the standard three axioms. The 129 local Lean modules from the earlier proof are unchanged. Nine modules in the stability development were added.

On macOS the system temporary directory can be an alias. The checker resolves it before testing that each output is new and stays inside the build directory. A regression test with Python 3.11 and 3.12 confirmed that a fresh compilation succeeds and reusing the same output is rejected.

The decimal calculations test examples and use rounding. The limit arguments are in the paper. The Lean replay trusts the pinned compiler, its kernel and the Mathlib dependency cache. It rejects extra reported axioms outside `propext`, `Classical.choice` and `Quot.sound`. The source scan is a supplementary check. Only the code under [lean](../lean/), [formal](../formal/) and [majorization/src](../majorization/src/) belongs to the active local import graph.

## A second check of the last branch

For 11 and 13 vertices the word enumeration also tests which pairs of distinct sites must occur inside a long block for every shift. It tests both a single pair and two pairs sharing a site. Here is the extra check in `alternative_bound` for a forced pair \(AB\). This calculation avoids the integer comparison in Theorem 15.

Let \(x,y,z\) be the edge counts for \(AB,AC,BC\), put \(D=d_{AB}=1-u^2\) and write \(U=y+z=c_C\). With a total mass \(v\) on \(A,B\), divide it in the ratio \(y:z\). The capacity test gives
\[
  4v(1-v)(y d_{AC}+z d_{BC})/U+4v^2 yz D/U^2\le1 .
\]
Set \(v=1/(1+\sqrt{1-4yzD/U^2})\), taking the limit from below at 1. Thus
\[
  2E\le 2xD+U+\sqrt{(y-z)^2+4yz u^2}.
\]
The case \(U=0\) follows directly from \(E=xD\). Write \(P=T-2-c_A,\ Q=T-2-c_B,\ H=4m-4\). Using \(y-z=Q-P\) and \(2x=2(T-2)-P-Q-U\), the desired bound \(E\le T-2+J(u)\) follows if
\[
 (P+Q)D+Hu+(H-U)u^2\ \ge\ \sqrt{(P-Q)^2D+U^2 u^2}.
\]
Increasing \(U\) to \(\max\{U,H\}\) makes the inequality stronger. The left side is then concave in \(u\). The right side is the norm of a vector affine in \(u\), since \(U\ge |P-Q|\). The program checks both endpoints of \([0,u_*]\) exactly for every forced cut triple in the enumeration. This verifies the entire interval for those triples only. The paper proves the all-size claim.

