/-
Adapted on 16 Dec 2026 for Lean 4.24 from Tejasvi Singh Tomar's
euclidean-prices-tensors-graphs, anc/lean, 9f03cecf86ec89d913babc70d65d04c19db5d66b.
Apache License 2.0. See upstream/LICENSE. Changes described in README.md.
-/
import CapsetPaper.Metric.Geodesic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Euclidean cones

The **Euclidean cone** `C(Z)` over a metric space `Z` of diameter at most `π` is
`[0, ∞) × Z` with `{0} × Z` collapsed to the apex `o` and the metric
`|tu, t'u'|² = t² + t'² - 2tt' cos d(u, u')` [BH, I.5.6] (paper, §2.4).

**Form (polar coordinates).**  Making `C(Z)` a Lean metric space needs the triangle inequality
for this formula, a proof.  The paper only ever uses `C(Z)` through isometric copies ("`C(Σ)`
embedded isometrically as a convex subset of `T`", "an isometric embedding of `C(Σ̄_y Y)` into
`Y_y`"), so we describe such copies by maps `ι : ℝ → Z → T` in polar coordinates:

* `coneDist t u t' u' = √(t² + t'² - 2tt' cos d(u, u'))`;
* `IsConeEmbedding ι` — `dist (ι t u) (ι t' u') = coneDist t u t' u'` for all `t, t' ≥ 0`.
  This is exactly an isometric embedding of `C(Z)` into `T` sending `tu` to `ι t u`
  (the apex goes to `ι 0 u`, which does not depend on `u`);
* `coneImage ι` — its image;
* `IsEuclideanCone ι` — `ι` is an isometric embedding onto `K`, i.e. `K` *is* `C(Z)` in polar
  coordinates `ι` (determined up to isometry; existence is `cone_exists` in
  `Metric/Library.lean`).

The paper writes `t u` (or `t · [c]`) for the point `ι t u`.  `DiamLePi Z` is the standing
assumption `diam Z ≤ π`.
-/

section

namespace CapsetPaper.Geom

open Set

variable {Z : Type*} [MetricSpace Z] {T : Type*} [MetricSpace T]

/-- `diam Z ≤ π`: all distances of `Z` are at most `π`. -/
def DiamLePi (Z : Type*) [MetricSpace Z] : Prop := ∀ u u' : Z, dist u u' ≤ Real.pi

/-- The cone distance `|tu, t'u'| = (t² + t'² - 2tt' cos d(u,u'))^{1/2}` [BH, I.5.6]. -/
noncomputable def coneDist (t : ℝ) (u : Z) (t' : ℝ) (u' : Z) : ℝ :=
  Real.sqrt (t ^ 2 + t' ^ 2 - 2 * t * t' * Real.cos (dist u u'))

/-- `ι` is an **isometric embedding of the Euclidean cone `C(Z)` into `T`**, in polar
coordinates: `dist (ι t u) (ι t' u') = coneDist t u t' u'` for all `t, t' ≥ 0`. -/
def IsConeEmbedding (ι : ℝ → Z → T) : Prop :=
  ∀ (t t' : ℝ) (u u' : Z), 0 ≤ t → 0 ≤ t' → dist (ι t u) (ι t' u') = coneDist t u t' u'

/-- The image `{ι t u : t ≥ 0, u ∈ Z}` of a cone embedding. -/
def coneImage (ι : ℝ → Z → T) : Set T := {x | ∃ t : ℝ, 0 ≤ t ∧ ∃ u : Z, ι t u = x}

/-- `ι` embeds `C(Z)` isometrically **as a convex subset** of `T`. -/
def IsConvexConeEmbedding (ι : ℝ → Z → T) : Prop :=
  IsConeEmbedding ι ∧ IsGeodConvex (coneImage ι)

/-- `K` **is the Euclidean cone `C(Z)`** with polar coordinates `ι`: `ι` is a cone embedding
onto `K`. -/
def IsEuclideanCone {K : Type*} [MetricSpace K] (ι : ℝ → Z → K) : Prop :=
  IsConeEmbedding ι ∧ coneImage ι = univ

end CapsetPaper.Geom

end
