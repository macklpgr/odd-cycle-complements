/-
Adapted on 16 Dec 2026 for Lean 4.24 from Tejasvi Singh Tomar's
euclidean-prices-tensors-graphs, anc/lean, 9f03cecf86ec89d913babc70d65d04c19db5d66b.
Apache License 2.0. See upstream/LICENSE. Changes described in README.md.
-/
import CapsetPaper.Metric.Angle
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Spaces of directions and their completions; links

For a point `y` of a metric space `Y`, two nontrivial geodesics issuing from `y` define the same
direction if their Alexandrov angle is `0`; the **space of directions** `Σ_y Y` is the set of
classes with the angle metric, and `Σ̄_y Y` is its metric completion [BH, II.3.18].

**Form (characterization).**  Building `Σ_y Y` as a quotient metric space needs the triangle
inequality for Alexandrov angles [BH, I.1.14], a proof.  We therefore describe `Σ̄_y Y` by its
universal property, which determines it up to a unique isometry:

`IsDirectionsCompletion y dir` — `Sig` is a complete metric space and `dir` sends each
nontrivial geodesic `c` issuing from `y` to a point `dir c` (its direction, the class `[c]`) so
that `dist (dir c) (dir c') = alexAngle c c'`, and the directions are dense in `Sig`.

Then `{dir c}` (with the induced metric) is `Σ_y Y`, and `Sig` is `Σ̄_y Y`.  Statements about
"`Σ̄_y Y`" quantify over all such pairs `(Sig, dir)`; that one exists is the library statement
`directions_completion_exists` (`Metric/Library.lean`).

* `directionOf dir y p` — the direction at `y` of the geodesic `[y, p]` (for `p ≠ y`).
* **Links.**  The *link* of a space `Σ` at a point `v` (as in §5.3 of the paper) is its space of
  directions `Σ_v Σ`; the angles `ψ` at `v` in `Σ` are `angleAt v u u'` (`Metric/Angle.lean`).
-/

section

namespace CapsetPaper.Geom

open Set

variable {Y : Type*} [MetricSpace Y]

/-- `(Sig, dir)` is **the completion `Σ̄_y Y` of the space of directions at `y`** [BH, II.3.18]:
`Sig` is complete; for nontrivial geodesics `c, c'` issuing from `y`,
`dist (dir c) (dir c') = alexAngle c c'` (the angle metric); and every point of `Sig` is a limit
of directions `dir c`. -/
def IsDirectionsCompletion (y : Y) {Sig : Type*} [MetricSpace Sig] (dir : (ℝ → Y) → Sig) :
    Prop :=
  CompleteSpace Sig ∧
    (∀ c c' : ℝ → Y, IsGeodesicFrom c y → IsGeodesicFrom c' y →
      dist (dir c) (dir c') = alexAngle c c') ∧
    (∀ z : Sig, ∀ ε : ℝ, 0 < ε → ∃ c : ℝ → Y, IsGeodesicFrom c y ∧ dist (dir c) z < ε)

/-- The direction at `y` of the geodesic `[y, p]` (meaningful for `p ≠ y` in a uniquely geodesic
space). -/
noncomputable def directionOf {Sig : Type*} (dir : (ℝ → Y) → Sig) (y p : Y) : Sig :=
  dir (geodPath y p)

end CapsetPaper.Geom

end
