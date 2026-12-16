/-
Adapted on 16 Dec 2026 for Lean 4.24 from Tejasvi Singh Tomar's
euclidean-prices-tensors-graphs, anc/lean, 9f03cecf86ec89d913babc70d65d04c19db5d66b.
Apache License 2.0. See upstream/LICENSE. Changes described in README.md.
-/
import CapsetPaper.Metric.Geodesic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Comparison angles and Alexandrov angles

* `compAngle p x y` — the Euclidean comparison angle `∠̄_p(x, y)` [BH, I.1.12]: the angle at
  `p̄` of a comparison triangle `Δ̄(p, x, y) ⊂ E²`, i.e. (law of cosines)
  `arccos ((d(p,x)² + d(p,y)² - d(x,y)²) / (2 d(p,x) d(p,y)))`.  (Meaningful for `x ≠ p ≠ y`;
  only such arguments are used.)
* `alexAngle c c'` — the Alexandrov (upper) angle [BH, I.1.12] between two geodesics issuing
  from `c 0` (`= c' 0`): `limsup_{t, t' → 0⁺} ∠̄_{c(0)}(c(t), c'(t'))`, the `limsup` along the
  product filter `𝓝[>] 0 ×ˢ 𝓝[>] 0`.  Since the comparison angles lie in `[0, π]` this is
  `lim_{ε → 0} sup_{0 < t, t' < ε} ∠̄`, as in B–H.  In a CAT(0) space the angle is a limit in
  the strict sense [BH, II.3.1] (statement `CAT0_angle_strict` in `Metric/Library.lean`).
* `geodPath x y` — a chosen geodesic path from `x` to `y` (if one exists); in a uniquely
  geodesic space it is *the* geodesic `[x, y]` on `[0, dist x y]`.
* `angleAt y p q` — the Alexandrov angle at `y` between the geodesics `[y, p]` and `[y, q]`.
-/

section

namespace CapsetPaper.Geom

open Set Filter Topology

variable {X : Type*} [MetricSpace X]

/-- The **Euclidean comparison angle** `∠̄_p(x, y)` [BH, I.1.12]: the angle at `p̄` of the
comparison triangle in `E²` with side lengths `d(p,x), d(p,y), d(x,y)`, written with the law of
cosines. -/
noncomputable def compAngle (p x y : X) : ℝ :=
  Real.arccos ((dist p x ^ 2 + dist p y ^ 2 - dist x y ^ 2) / (2 * dist p x * dist p y))

/-- The **Alexandrov (upper) angle** [BH, I.1.12] between geodesics `c, c'` issuing from the
common point `c 0 = c' 0`: `limsup_{(t,t') → (0⁺,0⁺)} compAngle (c 0) (c t) (c' t')`. -/
noncomputable def alexAngle (c c' : ℝ → X) : ℝ :=
  limsup (fun st : ℝ × ℝ => compAngle (c 0) (c st.1) (c' st.2))
    (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ))

/-- A chosen geodesic path from `x` to `y` (the constant path at `x` if there is none).  In a
uniquely geodesic space it agrees with every geodesic path from `x` to `y` on `[0, dist x y]`. -/
noncomputable def geodPath (x y : X) : ℝ → X := by
  classical
  exact if h : ∃ c : ℝ → X, IsGeodesicPath c x y then Classical.choose h else fun _ => x

/-- The **angle at `y` between `[y, p]` and `[y, q]`**: the Alexandrov angle between the
geodesics `geodPath y p` and `geodPath y q` (used for `p, q ≠ y` in uniquely geodesic
spaces). -/
noncomputable def angleAt (y p q : X) : ℝ := alexAngle (geodPath y p) (geodPath y q)

end CapsetPaper.Geom

end
