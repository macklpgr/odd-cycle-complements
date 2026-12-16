/-
Adapted on 16 Dec 2026 for Lean 4.24 from Tejasvi Singh Tomar's
euclidean-prices-tensors-graphs, anc/lean, 9f03cecf86ec89d913babc70d65d04c19db5d66b.
Apache License 2.0. See upstream/LICENSE. Changes described in README.md.
-/
import CapsetPaper.Metric.CAT0
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-!
# CAT(1) spaces (spherical comparison)

* `S2` — the unit sphere of `ℝ³` and `sphDist` its intrinsic (angular) metric
  `sphDist u v = ∠(u, v) = arccos ⟪u, v⟫`: the model space `M²₁`.
* `IsCAT1 X` — [BH, II.1.1] for κ = 1: `X` is `π`-geodesic (points at distance `< π` are joined
  by a geodesic) and every geodesic triangle of perimeter `< 2π` satisfies the comparison
  inequality with its comparison triangle in `S²`.  This is the textbook definition by
  spherical triangle comparison (not via cones; that CAT(1) spaces are exactly the spaces whose
  Euclidean cone is CAT(0) is Berestovskii's theorem, stated in `Metric/Library.lean`).
* `sphCompAngle A B C = arccos ((cos C - cos A cos B) / (sin A sin B))` — the paper's
  `γ(A, B; C)` of Proposition 5.5: the angle opposite the side `C` in the spherical triangle
  with sides `A, B, C` (spherical law of cosines).
-/

section

namespace CapsetPaper.Geom

open Set

/-- Euclidean 3-space. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere `S² ⊂ ℝ³` (as a set of vectors; its metric is `sphDist`, not the chordal
metric inherited from `ℝ³`). -/
abbrev S2 : Type := Metric.sphere (0 : E3) 1

/-- The intrinsic (great-circle) metric of `S²`: the angle between the unit vectors, which is
`arccos ⟪u, v⟫` for unit vectors. -/
noncomputable def sphDist (u v : S2) : ℝ := InnerProductGeometry.angle (u : E3) (v : E3)

/-- **CAT(1)** [BH, II.1.1] (κ = 1, `D₁ = π`): `X` is `π`-geodesic, and every geodesic triangle
of perimeter `< 2π` satisfies the CAT(1) inequality: for every comparison triangle in `S²`
(with the angular metric) and all points `x, y` of the triangle with comparison points
`x̄, ȳ`, `dist x y ≤ sphDist x̄ ȳ`. -/
def IsCAT1 (X : Type*) [MetricSpace X] : Prop :=
  IsDGeodesic Real.pi X ∧
    ∀ T : GeodesicTriangle X, T.perimeter < 2 * Real.pi → T.SatisfiesComparison sphDist

/-- The paper's `γ(A, B; C) = arccos ((cos C - cos A · cos B) / (sin A · sin B))`
(Proposition 5.5): the angle opposite `C` in the spherical triangle with sides `A, B, C`.
(Lean's `Real.arccos` is total: it is `π` below `-1` and `0` above `1`; division by zero gives
`0`.  The paper uses it only for `0 < A, B < π` and valid spherical triangles.) -/
noncomputable def sphCompAngle (A B C : ℝ) : ℝ :=
  Real.arccos ((Real.cos C - Real.cos A * Real.cos B) / (Real.sin A * Real.sin B))

end CapsetPaper.Geom

end
