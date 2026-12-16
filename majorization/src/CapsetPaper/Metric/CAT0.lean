/-
Adapted on 16 Dec 2026 for Lean 4.24 from Tejasvi Singh Tomar's
euclidean-prices-tensors-graphs, anc/lean, 9f03cecf86ec89d913babc70d65d04c19db5d66b.
Apache License 2.0. See upstream/LICENSE. Changes described in README.md.
-/
import CapsetPaper.Metric.Geodesic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# CAT(0) and Hadamard spaces; geodesic triangles and comparison

* `IsCAT0 X` — **the definition used throughout**: `X` is a geodesic space satisfying the
  **CN inequality of Bruhat–Tits**: for all `x, y, z` and every midpoint `m` of `y, z`,
  `d(x,m)² ≤ ½ d(x,y)² + ½ d(x,z)² - ¼ d(y,z)²`.
  (Bruhat–Tits; [BH, Exercise II.1.9(1)]: a geodesic space is CAT(0) iff it
  satisfies the CN inequality.)
* `IsHadamard X` — complete CAT(0) (the paper's "Hadamard").
* `GeodesicTriangle X`, `SatisfiesComparison dM T` — geodesic triangles [BH, I.1.9] and the
  CAT(κ) comparison inequality against a model space `(M, dM)` [BH, II.1.1], in literal form:
  for every comparison triangle `v̄` in `M` (same side lengths) and all points `x, y` of the
  triangle with comparison points `x̄, ȳ`, `d(x, y) ≤ dM(x̄, ȳ)`.
* `IsCAT0Comparison X` — the textbook definition [BH, II.1.1] for κ = 0: geodesic, and every
  geodesic triangle satisfies the comparison inequality with the Euclidean plane `E² = ℝ²`.
* `CAT0_iff_comparison` — the statement (a `Prop`, to be proved if
  needed) that the two definitions agree.

**Comparison points.**  B–H call `x̄ ∈ [v̄ᵢ, v̄ᵢ₊₁]` the comparison point of
`x = cᵢ(s) ∈ [vᵢ, vᵢ₊₁]` if `dM(v̄ᵢ, x̄) = s`.  We encode "`x̄` lies on the comparison segment
at distance `s` from `v̄ᵢ`" by `dM(v̄ᵢ, x̄) = s ∧ dM(x̄, v̄ᵢ₊₁) = ℓᵢ - s` (`ℓᵢ` the side length).
In `E²`, and in `S²` for sides of length `< π` (automatic when the perimeter is `< 2π`), these
two equalities characterize the points of the (unique) segment, so the encoding is literal.
Comparison triangles exist in `E²` always and in `S²` when the perimeter is `< 2π`
[BH, I.2.14], so the universal quantification over them is not vacuous.
-/

section

namespace CapsetPaper.Geom

open Set

variable {X : Type*} [MetricSpace X]

/-- **CAT(0)** (the definition used in this library): a geodesic space satisfying the
Bruhat–Tits CN inequality: for all `x, y, z, m ∈ X` with `m` a midpoint of `y` and `z`,
`dist x m ^ 2 ≤ dist x y ^ 2 / 2 + dist x z ^ 2 / 2 - dist y z ^ 2 / 4`.
[BH, Exercise II.1.9(1)] shows that this is equivalent to the comparison definition [BH, II.1.1]
(`IsCAT0Comparison`); that equivalence is the statement `CAT0_iff_comparison`. -/
def IsCAT0 (X : Type*) [MetricSpace X] : Prop :=
  IsGeodesicSpace X ∧
    ∀ x y z m : X, IsMidpoint m y z →
      dist x m ^ 2 ≤ dist x y ^ 2 / 2 + dist x z ^ 2 / 2 - dist y z ^ 2 / 4

/-- **Hadamard space**: a complete CAT(0) space. -/
def IsHadamard (X : Type*) [MetricSpace X] : Prop :=
  IsCAT0 X ∧ CompleteSpace X

/-- A **geodesic triangle** [BH, I.1.9]: three vertices `vtx 0, vtx 1, vtx 2` and a choice of
geodesic sides; side `i` is a geodesic path from `vtx i` to `vtx (i + 1)` (indices mod 3). -/
structure GeodesicTriangle (X : Type*) [MetricSpace X] where
  /-- the vertices -/
  vtx : Fin 3 → X
  /-- the sides: `side i` is a geodesic path from `vtx i` to `vtx (i + 1)` -/
  side : Fin 3 → ℝ → X
  side_isGeodesic : ∀ i : Fin 3, IsGeodesicPath (side i) (vtx i) (vtx (i + 1))

namespace GeodesicTriangle

/-- Length of side `i`, `dist (vtx i) (vtx (i + 1))`. -/
def sideLength (T : GeodesicTriangle X) (i : Fin 3) : ℝ := dist (T.vtx i) (T.vtx (i + 1))

/-- The perimeter. -/
def perimeter (T : GeodesicTriangle X) : ℝ := T.sideLength 0 + T.sideLength 1 + T.sideLength 2

/-- `v̄ : Fin 3 → M` is a **comparison triangle** for `T` in the model `(M, dM)`:
`dM (v̄ i) (v̄ (i + 1)) = sideLength i` for each `i`. -/
def IsComparisonTriangle {M : Type*} (dM : M → M → ℝ) (T : GeodesicTriangle X)
    (v : Fin 3 → M) : Prop :=
  ∀ i : Fin 3, dM (v i) (v (i + 1)) = T.sideLength i

/-- `x̄ ∈ M` is the **comparison point** of `T.side i s` (the point of side `i` at distance `s`
from `vtx i`) with respect to the comparison triangle `v̄`: `x̄` lies on the comparison side at
distance `s` from `v̄ i`, i.e. `dM (v̄ i) x̄ = s` and `dM x̄ (v̄ (i+1)) = sideLength i - s`. -/
def IsComparisonPoint {M : Type*} (dM : M → M → ℝ) (T : GeodesicTriangle X) (v : Fin 3 → M)
    (i : Fin 3) (s : ℝ) (x : M) : Prop :=
  dM (v i) x = s ∧ dM x (v (i + 1)) = T.sideLength i - s

/-- The **comparison (CAT) inequality** for `T` against the model `(M, dM)` [BH, II.1.1]: for
every comparison triangle and all points `x = side i s`, `y = side j t` of `T` with comparison
points `x̄, ȳ`, `dist x y ≤ dM x̄ ȳ`. -/
def SatisfiesComparison {M : Type*} (dM : M → M → ℝ) (T : GeodesicTriangle X) : Prop :=
  ∀ v : Fin 3 → M, T.IsComparisonTriangle dM v →
    ∀ (i j : Fin 3) (s t : ℝ), s ∈ Icc (0 : ℝ) (T.sideLength i) →
      t ∈ Icc (0 : ℝ) (T.sideLength j) →
      ∀ x y : M, T.IsComparisonPoint dM v i s x → T.IsComparisonPoint dM v j t y →
        dist (T.side i s) (T.side j t) ≤ dM x y

end GeodesicTriangle

/-- The Euclidean plane `E² = ℝ²`, the model space `M²₀`. -/
abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-- **CAT(0), textbook form** [BH, II.1.1] (κ = 0): `X` is geodesic and every geodesic triangle
satisfies the comparison inequality with comparison triangles in `E²`. -/
def IsCAT0Comparison (X : Type*) [MetricSpace X] : Prop :=
  IsGeodesicSpace X ∧
    ∀ T : GeodesicTriangle X, T.SatisfiesComparison (fun a b : E2 => dist a b)

/-- **Library statement** (to be proved later if needed): the CN definition and the comparison
definition of CAT(0) agree, for every metric space [BH, Exercise II.1.9(1)]. -/
def CAT0_iff_comparison.{u} : Prop :=
  ∀ (X : Type u) [MetricSpace X], IsCAT0 X ↔ IsCAT0Comparison X

end CapsetPaper.Geom

end
