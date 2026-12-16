/-
Adapted on 16 Dec 2026 for Lean 4.24 from Tejasvi Singh Tomar's
euclidean-prices-tensors-graphs, anc/lean, 9f03cecf86ec89d913babc70d65d04c19db5d66b.
Apache License 2.0. See upstream/LICENSE. Changes described in README.md.
-/
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Order.Interval.Set.Basic

/-!
# Geodesics, geodesic spaces and convex subsets

Vocabulary of the paper's §2.4 ("Metric geometry"), following Bridson–Haefliger [BH, I.1.3]:

* `IsGeodesicPath c x y` — `c` is a geodesic path from `x` to `y`: `c 0 = x`, `c ℓ = y` and
  `dist (c s) (c t) = |s - t|` for `s, t ∈ [0, ℓ]`, where `ℓ = dist x y` [BH, I.1.3].
* `geodImage c x y` — its image `c '' [0, ℓ]`, the geodesic segment it parametrizes.
* `geodSeg x y` — the union of all geodesic segments from `x` to `y`; in a uniquely geodesic
  space this is *the* segment `[x, y]`.
* `IsGeodesicFrom c y` — `c` is a nontrivial geodesic issuing from `y` (a geodesic path
  `[0, a] → X`, `a > 0`, with `c 0 = y`), as used for Alexandrov angles [BH, I.1.12, II.3].
* `IsConstSpeedGeodesic γ x y` — a constant-speed (linearly reparametrized) geodesic
  `[0, 1] → X` from `x` to `y` [BH, I.1.3].
* `IsGeodesicSpace X`, `IsUniquelyGeodesic X`, `IsDGeodesic D X` ("`D`-geodesic": points at
  distance `< D` are joined by a geodesic; [BH, I.1.3]).
* `IsGeodConvex C` — a subset `C` is convex if every two of its points are joined by a geodesic
  of `X` and every such geodesic lies in `C` [BH, I.1.3].
* `geodClosedConvexHull V` — the closed (geodesic) convex hull: the intersection of all closed
  convex subsets containing `V`.
* `IsMidpoint m x y`.

**Form.**  Paths are total functions `ℝ → X`; only their values on the parameter interval
(`[0, ℓ]`, `[0, a]` or `[0, 1]`) enter any definition, so this is the same notion as a map from
the closed interval.  Uniqueness of geodesics is stated as agreement on `[0, ℓ]`.
-/

section

namespace CapsetPaper.Geom

open Set

variable {X : Type*} [MetricSpace X]

/-- **Geodesic path** [BH, I.1.3]: a map `c` from `[0, ℓ]` to `X`, `ℓ = dist x y`, with
`c 0 = x`, `c ℓ = y` and `dist (c s) (c t) = |s - t|` for all `s, t ∈ [0, ℓ]`.
(B–H allow an arbitrary `ℓ`; it is forced to equal `dist x y`.) -/
def IsGeodesicPath (c : ℝ → X) (x y : X) : Prop :=
  c 0 = x ∧ c (dist x y) = y ∧
    ∀ s ∈ Icc (0 : ℝ) (dist x y), ∀ t ∈ Icc (0 : ℝ) (dist x y), dist (c s) (c t) = |s - t|

/-- The geodesic segment parametrized by a geodesic path `c` from `x` to `y`: `c '' [0, dist x y]`. -/
def geodImage (c : ℝ → X) (x y : X) : Set X := c '' Icc (0 : ℝ) (dist x y)

/-- The union of all geodesic segments from `x` to `y`.  In a uniquely geodesic space (e.g. a
CAT(0) space) this is the geodesic segment `[x, y]`. -/
def geodSeg (x y : X) : Set X := {z | ∃ c : ℝ → X, IsGeodesicPath c x y ∧ z ∈ geodImage c x y}

/-- A **nontrivial geodesic issuing from `y`** [BH, I.1.12, II.3.18]: `c 0 = y` and `c`
restricted to `[0, a]` is a geodesic path for some `a > 0`.  Alexandrov angles and directions
depend only on the germ of `c` at `0`. -/
def IsGeodesicFrom (c : ℝ → X) (y : X) : Prop :=
  c 0 = y ∧ ∃ a : ℝ, 0 < a ∧
    ∀ s ∈ Icc (0 : ℝ) a, ∀ t ∈ Icc (0 : ℝ) a, dist (c s) (c t) = |s - t|

/-- A **constant-speed geodesic** from `x` to `y` [BH, I.1.3, "linearly reparametrized
geodesic"], parametrized by `[0, 1]`: `γ 0 = x`, `γ 1 = y` and
`dist (γ s) (γ t) = |s - t| · dist x y` for `s, t ∈ [0, 1]`.  These are the curves along which
prices are convex in (H5). -/
def IsConstSpeedGeodesic (γ : ℝ → X) (x y : X) : Prop :=
  γ 0 = x ∧ γ 1 = y ∧
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (γ s) (γ t) = |s - t| * dist x y

/-- **Geodesic space** [BH, I.1.3]: every two points are joined by a geodesic path. -/
def IsGeodesicSpace (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ c : ℝ → X, IsGeodesicPath c x y

/-- **Uniquely geodesic space** [BH, I.1.3]: every two points are joined by exactly one
geodesic path (two geodesic paths from `x` to `y` agree on `[0, dist x y]`). -/
def IsUniquelyGeodesic (X : Type*) [MetricSpace X] : Prop :=
  IsGeodesicSpace X ∧
    ∀ (x y : X) (c c' : ℝ → X), IsGeodesicPath c x y → IsGeodesicPath c' x y →
      EqOn c c' (Icc (0 : ℝ) (dist x y))

/-- **`D`-geodesic** [BH, I.1.3]: every two points at distance `< D` are joined by a geodesic
path.  CAT(1) spaces are required to be `π`-geodesic. -/
def IsDGeodesic (D : ℝ) (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, dist x y < D → ∃ c : ℝ → X, IsGeodesicPath c x y

/-- **Convex subset** [BH, I.1.3]: every two points of `C` are joined by a geodesic path of `X`,
and the image of every such geodesic path lies in `C`. -/
def IsGeodConvex (C : Set X) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, (∃ c : ℝ → X, IsGeodesicPath c x y) ∧
    ∀ c : ℝ → X, IsGeodesicPath c x y → geodImage c x y ⊆ C

/-- The **closed (geodesic) convex hull** of `V`: the intersection of all closed convex subsets
of `X` containing `V` (this is `X` itself if there is none). -/
def geodClosedConvexHull (V : Set X) : Set X :=
  ⋂₀ {C : Set X | IsClosed C ∧ IsGeodConvex C ∧ V ⊆ C}

/-- `m` is a **midpoint** of `x` and `y`: `dist x m = dist m y = dist x y / 2`. -/
def IsMidpoint (m x y : X) : Prop :=
  dist x m = dist x y / 2 ∧ dist m y = dist x y / 2

end CapsetPaper.Geom

end
