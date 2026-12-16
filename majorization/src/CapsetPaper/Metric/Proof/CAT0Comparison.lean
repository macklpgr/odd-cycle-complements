/-
Adapted on 16 Dec 2026 for Lean 4.24 from Tejasvi Singh Tomar's
euclidean-prices-tensors-graphs, anc/lean, 9f03cecf86ec89d913babc70d65d04c19db5d66b.
Apache License 2.0. See upstream/LICENSE. Changes described in README.md.
-/
import CapsetPaper.Metric.Proof.CAT0Basic
import CapsetPaper.Metric.Proof.RTree
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# CN ⇔ triangle comparison (`CAT0_iff_comparison`, [BH, Exercise II.1.9(1)])

* (⇒) `comparison_of_cat0`: from Stewart's inequality (`cat0_stewart`, a consequence of CN), as for
  CAT(1) in `ConeCAT1.lean`: two points on one side by the triangle inequality in `E²`; two points
  on sides `[p, q]`, `[p, r]` by Stewart twice (vertex `q` on `[p, r]`, then the point of `[p, r]`
  on `[p, q]`), where in `E²` Stewart is an identity (`stewart_E2`).
* (⇐) `cat0_of_comparison`: the triangle `(y, z, x)` with side `[y, z]` through the midpoint `m`;
  its comparison triangle in `E²` (`exists_comparison_E2`) and Apollonius' identity.
-/

section

namespace CapsetPaper.Geom

open Set

universe u

/-! ### Euclidean plane facts -/

/-- In an inner product space, a point `X` with `|PX| = a`, `|XQ| = ℓ - a`, `|PQ| = ℓ > 0` is
`P + (a/ℓ)(Q - P)`. -/
theorem euc_point_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {P Q X : E}
    {ℓ a : ℝ} (hPQ : dist P Q = ℓ) (hℓ : 0 < ℓ) (hPX : dist P X = a) (hXQ : dist X Q = ℓ - a) :
    X - P = (a / ℓ) • (Q - P) := by
  have h1 : ‖X - P‖ = a := by rw [← dist_eq_norm, dist_comm]; exact hPX
  have h2 : ‖Q - P‖ = ℓ := by rw [← dist_eq_norm, dist_comm]; exact hPQ
  have h3 : ‖(X - P) - (Q - P)‖ = ℓ - a := by
    rw [sub_sub_sub_cancel_right, ← dist_eq_norm]; exact hXQ
  have hin : inner ℝ (X - P) (Q - P) = a * ℓ := by
    have := norm_sub_sq_real (X - P) (Q - P)
    rw [h1, h2, h3] at this
    linarith
  have hzero : ‖(X - P) - (a / ℓ) • (Q - P)‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, norm_smul, real_inner_smul_right, h1, h2, hin, Real.norm_eq_abs]
    have hℓ0 : ℓ ≠ 0 := hℓ.ne'
    rw [mul_pow, sq_abs]
    field_simp
    ring
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hzero
  rw [norm_eq_zero, sub_eq_zero] at this
  exact this

/-- **Stewart's identity** in an inner product space: for `X = P + t(Q - P)`,
`|XY|² = (1-t)|PY|² + t|QY|² - t(1-t)|PQ|²`. -/
theorem stewart_E2 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (P Q Y : E)
    (t : ℝ) {X : E} (hX : X - P = t • (Q - P)) :
    dist X Y ^ 2 = (1 - t) * dist P Y ^ 2 + t * dist Q Y ^ 2 - t * (1 - t) * dist P Q ^ 2 := by
  have hXY : X - Y = (P - Y) + t • (Q - P) := by rw [← hX]; abel
  simp only [dist_eq_norm]
  rw [hXY, norm_add_sq_real, norm_smul, real_inner_smul_right, Real.norm_eq_abs, mul_pow, sq_abs]
  have hQY : Q - Y = (P - Y) + (Q - P) := by abel
  have hPQ : ‖P - Q‖ = ‖Q - P‖ := norm_sub_rev P Q
  rw [hQY, norm_add_sq_real, hPQ]
  ring

variable {X : Type*} [MetricSpace X]

/-! ### (⇒) Comparison from CN -/

/-- **Two sides from a common vertex** (Euclidean comparison, from Stewart). -/
theorem two_sides_comparison_E2 (hX : IsCAT0 X) {p q r : X} {σ τ : ℝ → X}
    (hσ : IsGeodesicPath σ p q) (hτ : IsGeodesicPath τ p r) {P Q R : E2}
    (hPQ : dist P Q = dist p q) (hPR : dist P R = dist p r) (hQR : dist Q R = dist q r)
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) (dist p q)) (hb : b ∈ Icc (0 : ℝ) (dist p r)) {Xb Yb : E2}
    (hX1 : dist P Xb = a) (hX2 : dist Xb Q = dist p q - a) (hY1 : dist P Yb = b)
    (hY2 : dist Yb R = dist p r - b) :
    dist (σ a) (τ b) ≤ dist Xb Yb := by
  rcases eq_or_lt_of_le (dist_nonneg (x := p) (y := q)) with h1 | h1
  · have ha0 : a = 0 := le_antisymm (by linarith [ha.2]) ha.1
    rw [ha0, hσ.1, hτ.dist_start hb]
    have := dist_triangle P Xb Yb
    rw [hX1, hY1, ha0] at this
    linarith
  rcases eq_or_lt_of_le (dist_nonneg (x := p) (y := r)) with h2 | h2
  · have hb0 : b = 0 := le_antisymm (by linarith [hb.2]) hb.1
    rw [hb0, hτ.1, dist_comm, hσ.dist_start ha]
    have := dist_triangle P Yb Xb
    rw [hX1, hY1, hb0, dist_comm Yb Xb] at this
    linarith
  set ℓ₁ := dist p q with hℓ₁
  set ℓ₂ := dist p r with hℓ₂
  have eX := euc_point_eq hPQ h1 hX1 hX2
  have eY := euc_point_eq hPR h2 hY1 hY2
  -- step 1: vertex `q`, side `τ`
  have hb' : b / ℓ₂ ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hb.1 h2.le, (div_le_one h2).2 hb.2⟩
  have s1 := cat0_stewart X hX p r q τ hτ (b / ℓ₂) hb'
  rw [div_mul_cancel₀ b h2.ne'] at s1
  have q1 : dist Yb Q ^ 2 = (1 - b / ℓ₂) * dist P Q ^ 2 + (b / ℓ₂) * dist R Q ^ 2 -
      (b / ℓ₂) * (1 - b / ℓ₂) * dist P R ^ 2 := stewart_E2 P R Q (b / ℓ₂) eY
  have c1 : dist q (τ b) ^ 2 ≤ dist Yb Q ^ 2 := by
    rw [q1, hPQ, dist_comm R Q, hQR, hPR, dist_comm p q] at *
    rw [dist_comm q p] at s1
    linarith
  have c1' : dist (τ b) q ≤ dist Yb Q := by
    have := (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg (by norm_num : (2 : ℕ) ≠ 0)).1 c1
    rwa [dist_comm] at this
  -- step 2: vertex `τ b`, side `σ`
  have ha' : a / ℓ₁ ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ha.1 h1.le, (div_le_one h1).2 ha.2⟩
  have s2 := cat0_stewart X hX p q (τ b) σ hσ (a / ℓ₁) ha'
  rw [div_mul_cancel₀ a h1.ne'] at s2
  have dbp : dist (τ b) p = b := by rw [dist_comm]; exact hτ.dist_start hb
  rw [dbp] at s2
  have q2 : dist Xb Yb ^ 2 = (1 - a / ℓ₁) * dist P Yb ^ 2 + (a / ℓ₁) * dist Q Yb ^ 2 -
      (a / ℓ₁) * (1 - a / ℓ₁) * dist P Q ^ 2 := stewart_E2 P Q Yb (a / ℓ₁) eX
  have hsq : dist (τ b) q ^ 2 ≤ dist Yb Q ^ 2 := pow_le_pow_left₀ dist_nonneg c1' 2
  have hta : 0 ≤ a / ℓ₁ := ha'.1
  have c2 : dist (τ b) (σ a) ^ 2 ≤ dist Xb Yb ^ 2 := by
    rw [q2, hY1, dist_comm Q Yb, hPQ]
    have := mul_le_mul_of_nonneg_left hsq hta
    nlinarith [this]
  rw [dist_comm]
  exact pow_le_pow_iff_left₀ dist_nonneg dist_nonneg (by norm_num : (2 : ℕ) ≠ 0) |>.1 c2

theorem fin3_add_three' (k : Fin 3) : k + 1 + 1 + 1 = k := by fin_cases k <;> rfl

theorem geodPath_reverse {c : ℝ → X} {x y : X} (hc : IsGeodesicPath c x y) :
    IsGeodesicPath (fun t => c (dist x y - t)) y x := by
  refine ⟨?_, ?_, ?_⟩
  · show c (dist x y - 0) = y
    rw [sub_zero]; exact hc.2.1
  · show c (dist x y - dist y x) = x
    rw [dist_comm y x, sub_self]; exact hc.1
  · intro s hs t ht
    rw [dist_comm y x] at hs ht
    show dist (c (dist x y - s)) (c (dist x y - t)) = |s - t|
    rw [hc.2.2 _ ⟨by linarith [hs.2], by linarith [hs.1]⟩ _ ⟨by linarith [ht.2], by linarith [ht.1]⟩]
    rw [show dist x y - s - (dist x y - t) = -(s - t) by ring, abs_neg]

/-- **(⇒)** CN implies the comparison inequality for every geodesic triangle. -/
theorem comparison_of_cat0 (hX : IsCAT0 X) (T : GeodesicTriangle X) :
    T.SatisfiesComparison (fun a b : E2 => dist a b) := by
  intro v hv i j s t hs ht x y hx hy
  have same : ∀ (k : Fin 3) (s t : ℝ), s ∈ Icc (0 : ℝ) (T.sideLength k) →
      t ∈ Icc (0 : ℝ) (T.sideLength k) → ∀ x y : E2,
        T.IsComparisonPoint (fun a b : E2 => dist a b) v k s x →
        T.IsComparisonPoint (fun a b : E2 => dist a b) v k t y →
          dist (T.side k s) (T.side k t) ≤ dist x y := by
    intro k s t hs ht x y hx hy
    rw [(T.side_isGeodesic k).2.2 s hs t ht]
    have e1 := dist_triangle (v k) x y
    have e2 := dist_triangle (v k) y x
    have hx1 : dist (v k) x = s := hx.1
    have hy1 : dist (v k) y = t := hy.1
    rw [hx1, hy1] at e1 e2
    rw [dist_comm y x] at e2
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  have adj : ∀ (k : Fin 3) (s t : ℝ), s ∈ Icc (0 : ℝ) (T.sideLength k) →
      t ∈ Icc (0 : ℝ) (T.sideLength (k + 1)) → ∀ x y : E2,
        T.IsComparisonPoint (fun a b : E2 => dist a b) v k s x →
        T.IsComparisonPoint (fun a b : E2 => dist a b) v (k + 1) t y →
          dist (T.side k s) (T.side (k + 1) t) ≤ dist x y := by
    intro k s t hs ht x y hx hy
    have hk := T.side_isGeodesic k
    have hk1 := T.side_isGeodesic (k + 1)
    have hrev := geodPath_reverse hk
    have hℓk : T.sideLength k = dist (T.vtx k) (T.vtx (k + 1)) := rfl
    have hℓk1 : T.sideLength (k + 1) = dist (T.vtx (k + 1)) (T.vtx (k + 1 + 1)) := rfl
    have hvk : dist (v k) (v (k + 1)) = T.sideLength k := hv k
    have hvk1 : dist (v (k + 1)) (v (k + 1 + 1)) = T.sideLength (k + 1) := hv (k + 1)
    have hvk2 : dist (v (k + 1 + 1)) (v (k + 1 + 1 + 1)) = T.sideLength (k + 1 + 1) := hv (k + 1 + 1)
    have hℓk2 : T.sideLength (k + 1 + 1) = dist (T.vtx (k + 1 + 1)) (T.vtx k) := by
      show dist (T.vtx (k + 1 + 1)) (T.vtx (k + 1 + 1 + 1)) = _
      rw [fin3_add_three']
    rw [fin3_add_three', hℓk2] at hvk2
    rw [hℓk] at hvk
    rw [hℓk1] at hvk1
    have hx1 : dist (v k) x = s := hx.1
    have hx2 : dist x (v (k + 1)) = T.sideLength k - s := hx.2
    have hy1 : dist (v (k + 1)) y = t := hy.1
    have hy2 : dist y (v (k + 1 + 1)) = T.sideLength (k + 1) - t := hy.2
    have key := two_sides_comparison_E2 hX hrev hk1
      (p := T.vtx (k + 1)) (q := T.vtx k) (r := T.vtx (k + 1 + 1))
      (P := v (k + 1)) (Q := v k) (R := v (k + 1 + 1))
      (by rw [dist_comm, hvk, dist_comm])
      hvk1
      (by rw [dist_comm, hvk2, dist_comm])
      (a := T.sideLength k - s) (b := t)
      ⟨by linarith [hs.2], by rw [dist_comm, ← hℓk]; linarith [hs.1]⟩
      (by rw [← hℓk1]; exact ht)
      (Xb := x) (Yb := y)
      (by rw [dist_comm]; exact hx2)
      (by rw [dist_comm, hx1, dist_comm, ← hℓk]; ring)
      hy1
      (by rw [← hℓk1]; exact hy2)
    have harg : T.side k (dist (T.vtx k) (T.vtx (k + 1)) - (T.sideLength k - s)) =
        T.side k s := by
      rw [← hℓk]; ring_nf
    rw [harg] at key
    exact key
  show dist (T.side i s) (T.side j t) ≤ dist x y
  fin_cases i <;> fin_cases j
  · exact same 0 s t hs ht x y hx hy
  · exact adj 0 s t hs ht x y hx hy
  · show dist (T.side 0 s) (T.side 2 t) ≤ dist x y
    rw [dist_comm, dist_comm x]; exact adj 2 t s ht hs y x hy hx
  · show dist (T.side 1 s) (T.side 0 t) ≤ dist x y
    rw [dist_comm, dist_comm x]; exact adj 0 t s ht hs y x hy hx
  · exact same 1 s t hs ht x y hx hy
  · exact adj 1 s t hs ht x y hx hy
  · exact adj 2 s t hs ht x y hx hy
  · show dist (T.side 2 s) (T.side 1 t) ≤ dist x y
    rw [dist_comm, dist_comm x]; exact adj 1 t s ht hs y x hy hx
  · exact same 2 s t hs ht x y hx hy

/-! ### (⇐) CN from comparison -/

/-- A point of the plane from coordinates. -/
noncomputable def planePt (a b : ℝ) : E2 := !₂[a, b]

theorem planePt_dist (a b c d : ℝ) :
    dist (planePt a b) (planePt c d) = Real.sqrt ((a - c) ^ 2 + (b - d) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [planePt, Real.dist_eq, sq_abs]

/-- **(⇐)** The comparison inequality implies CN. -/
theorem cat0_of_comparison (hX : IsCAT0Comparison X) : IsCAT0 X := by
  refine ⟨hX.1, fun x y z m hm => ?_⟩
  obtain ⟨hym, hmz⟩ := hm
  set d₀ := dist y z with hd₀
  rcases eq_or_lt_of_le (dist_nonneg (x := y) (y := z)) with h0 | hpos
  · -- `y = z = m`
    have hyz : y = z := dist_eq_zero.1 h0.symm
    have hd0 : d₀ = 0 := by rw [hd₀]; exact h0.symm
    have hmy : m = y := by
      have : dist y m = 0 := by rw [hym, hd0]; ring
      exact (dist_eq_zero.1 this).symm
    rw [hmy, ← hyz, hd0]
    nlinarith [sq_nonneg (dist x y)]
  -- the triangle `(y, z, x)` with side `[y, z]` through `m`
  obtain ⟨c₁, hc₁⟩ := hX.1 y m
  obtain ⟨c₂, hc₂⟩ := hX.1 m z
  have hsum : dist y m + dist m z = dist y z := by rw [hym, hmz]; ring
  have h0' := hc₁.concat hc₂ hsum
  obtain ⟨c₃, hc₃⟩ := hX.1 z x
  obtain ⟨c₄, hc₄⟩ := hX.1 x y
  let T : GeodesicTriangle X :=
    { vtx := ![y, z, x]
      side := ![fun s => if s ≤ dist y m then c₁ s else c₂ (s - dist y m), c₃, c₄]
      side_isGeodesic := by
        intro i
        fin_cases i
        · exact h0'
        · exact hc₃
        · exact hc₄ }
  -- the comparison triangle `(0, 0), (d₀, 0), (u, w)`
  set d₁ := dist z x with hd₁
  set d₂ := dist x y with hd₂
  set u := (d₀ ^ 2 + d₂ ^ 2 - d₁ ^ 2) / (2 * d₀) with hu
  have t1 : d₁ ≤ d₀ + d₂ := by
    have h1 := dist_triangle z y x
    have h2 := dist_comm z y
    have h3 := dist_comm y x
    rw [hd₁, hd₀, hd₂]; linarith
  have t2 : d₀ ≤ d₁ + d₂ := by
    have h1 := dist_triangle y x z
    have h2 := dist_comm x z
    have h3 := dist_comm y x
    rw [hd₁, hd₀, hd₂]; linarith
  have t3 : d₂ ≤ d₀ + d₁ := by
    have h1 := dist_triangle x z y
    have h2 := dist_comm x z
    have h3 := dist_comm z y
    rw [hd₁, hd₀, hd₂]; linarith
  have hd₁0 : 0 ≤ d₁ := dist_nonneg
  have hd₂0 : 0 ≤ d₂ := dist_nonneg
  have hd₀0 : 0 < d₀ := hpos
  have hu2 : u ^ 2 ≤ d₂ ^ 2 := by
    have e1 : (d₀ - d₂) ^ 2 ≤ d₁ ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have e2 : d₁ ^ 2 ≤ (d₀ + d₂) ^ 2 := pow_le_pow_left₀ hd₁0 t1 2
    have hA1 : d₀ ^ 2 + d₂ ^ 2 - d₁ ^ 2 ≤ 2 * d₀ * d₂ := by nlinarith
    have hA2 : -(2 * d₀ * d₂) ≤ d₀ ^ 2 + d₂ ^ 2 - d₁ ^ 2 := by nlinarith
    have hA : (d₀ ^ 2 + d₂ ^ 2 - d₁ ^ 2) ^ 2 ≤ (2 * d₀ * d₂) ^ 2 := sq_le_sq' hA2 hA1
    rw [hu, div_pow, div_le_iff₀ (by positivity)]
    nlinarith [hA]
  set w := Real.sqrt (d₂ ^ 2 - u ^ 2) with hw
  have hw2 : w ^ 2 = d₂ ^ 2 - u ^ 2 := Real.sq_sqrt (by linarith)
  let v : Fin 3 → E2 := ![planePt 0 0, planePt d₀ 0, planePt u w]
  have hv : T.IsComparisonTriangle (fun a b : E2 => dist a b) v := by
    intro i
    fin_cases i
    · show dist (planePt 0 0) (planePt d₀ 0) = dist y z
      rw [planePt_dist]
      rw [show (0 - d₀) ^ 2 + (0 - 0 : ℝ) ^ 2 = d₀ ^ 2 by ring, Real.sqrt_sq hpos.le]
    · show dist (planePt d₀ 0) (planePt u w) = dist z x
      rw [planePt_dist, ← hd₁]
      rw [show (d₀ - u) ^ 2 + (0 - w) ^ 2 = d₁ ^ 2 by
        rw [show (0 - w) ^ 2 = w ^ 2 by ring, hw2, hu]; field_simp; ring]
      exact Real.sqrt_sq dist_nonneg
    · show dist (planePt u w) (planePt 0 0) = dist x y
      rw [planePt_dist, ← hd₂]
      rw [show (u - 0) ^ 2 + (w - 0) ^ 2 = d₂ ^ 2 by rw [sub_zero, sub_zero, hw2]; ring]
      exact Real.sqrt_sq dist_nonneg
  -- the midpoint and the vertex `x`
  have hs : d₀ / 2 ∈ Icc (0 : ℝ) (T.sideLength 0) :=
    ⟨by positivity, by show d₀ / 2 ≤ dist y z; linarith⟩
  have ht : (0 : ℝ) ∈ Icc (0 : ℝ) (T.sideLength 2) := ⟨le_rfl, dist_nonneg⟩
  have hmx : T.IsComparisonPoint (fun a b : E2 => dist a b) v 0 (d₀ / 2) (planePt (d₀ / 2) 0) := by
    constructor
    · show dist (planePt 0 0) (planePt (d₀ / 2) 0) = d₀ / 2
      rw [planePt_dist, show (0 - d₀ / 2) ^ 2 + (0 - 0 : ℝ) ^ 2 = (d₀ / 2) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    · show dist (planePt (d₀ / 2) 0) (planePt d₀ 0) = dist y z - d₀ / 2
      rw [planePt_dist, show (d₀ / 2 - d₀) ^ 2 + (0 - 0 : ℝ) ^ 2 = (d₀ / 2) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
      ring
  have hxx : T.IsComparisonPoint (fun a b : E2 => dist a b) v 2 0 (planePt u w) := by
    constructor
    · show dist (planePt u w) (planePt u w) = 0
      exact dist_self _
    · show dist (planePt u w) (planePt 0 0) = dist x y - 0
      rw [sub_zero]
      exact hv 2
  have hcomp := hX.2 T v hv 0 2 (d₀ / 2) 0 hs ht _ _ hmx hxx
  have hm0 : T.side 0 (d₀ / 2) = m := by
    show (if d₀ / 2 ≤ dist y m then c₁ (d₀ / 2) else c₂ (d₀ / 2 - dist y m)) = m
    have : d₀ / 2 = dist y m := by rw [hym]
    rw [if_pos this.le, this]
    exact hc₁.2.1
  have hx0 : T.side 2 0 = x := hc₄.1
  rw [hm0, hx0] at hcomp
  -- Apollonius in the plane
  have happ : dist (planePt (d₀ / 2) 0) (planePt u w) ^ 2 = d₂ ^ 2 / 2 + d₁ ^ 2 / 2 - d₀ ^ 2 / 4 := by
    rw [planePt_dist, Real.sq_sqrt (by positivity), show (0 - w) ^ 2 = w ^ 2 by ring, hw2, hu]
    field_simp
    ring
  have hsq : dist x m ^ 2 ≤ dist (planePt (d₀ / 2) 0) (planePt u w) ^ 2 := by
    rw [dist_comm]
    exact pow_le_pow_left₀ dist_nonneg hcomp 2
  rw [happ] at hsq
  rw [dist_comm x z]
  linarith

/-- **`CAT0_iff_comparison`** [BH, Exercise II.1.9(1)]. -/
theorem CAT0_iff_comparison_proof : CAT0_iff_comparison.{u} := by
  intro X _
  exact ⟨fun h => ⟨h.1, comparison_of_cat0 h⟩, cat0_of_comparison⟩

end CapsetPaper.Geom

end

#print axioms CapsetPaper.Geom.CAT0_iff_comparison_proof
