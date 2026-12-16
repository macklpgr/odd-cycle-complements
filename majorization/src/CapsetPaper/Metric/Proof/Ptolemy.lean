/-
Adapted on 16 Dec 2026 for Lean 4.24 from Tejasvi Singh Tomar's
euclidean-prices-tensors-graphs, anc/lean, 9f03cecf86ec89d913babc70d65d04c19db5d66b.
Apache License 2.0. See upstream/LICENSE. Changes described in README.md.
-/
import CapsetPaper.Metric.Proof.CAT0Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.LinearCombination

/-!
# CAT(0) spaces are Ptolemaic

`cat0_Ptolemaic : CAT0_Ptolemaic` [FLS07, Theorem 1.3].  For `a, b, c, e` with `L = d(c,e) > 0`,
put `α = d(a,c)`, `β = d(a,e)`, `γ = d(b,c)`, `δ = d(b,e)` and place comparison points in the
plane (`ℂ`): `c̄ = 0`, `ē = L`, `ā = (xa, ya)` above and `b̄ = (xb, -yb)` below the real axis
(`exists_tri_coords`).  For the point `p_t` at fraction `t` of the geodesic `[c, e]`, Stewart's
inequality (`cat0_stewart`) gives `d(a, p_t) ≤ |ā - tL|` and `d(b, p_t) ≤ |b̄ - tL|`.  Then
(`planar_ptolemy_cases`):
* if the segment `[ā, b̄]` meets `[0, L]` at `x`, `d(a,b) ≤ |ā - x| + |x - b̄| = |ā - b̄|`, and
  Ptolemy in `ℂ` (`complex_ptolemy`) gives `|ā - b̄| L ≤ αδ + βγ`;
* otherwise the quadrilateral is reflex at `c̄` or at `ē`; then `d(a,b) ≤ α + γ` (resp. `β + δ`)
  and Ptolemy for the configuration straightened at `c̄` (resp. `ē`) gives
  `(α + γ) L ≤ αδ + βγ` (`reflex_bound`).
-/

section

namespace CapsetPaper.Geom

open Set

universe u

/-! ### Planar facts -/

/-- **Ptolemy's inequality in `ℂ`**: `|z₁ - z₂| |z₃ - z₄| ≤ |z₁ - z₃| |z₂ - z₄| + |z₁ - z₄| |z₃ - z₂|`. -/
theorem complex_ptolemy (z₁ z₂ z₃ z₄ : ℂ) :
    ‖z₁ - z₂‖ * ‖z₃ - z₄‖ ≤ ‖z₁ - z₃‖ * ‖z₂ - z₄‖ + ‖z₁ - z₄‖ * ‖z₃ - z₂‖ := by
  have h : (z₁ - z₂) * (z₃ - z₄) = (z₁ - z₃) * (z₂ - z₄) + (z₁ - z₄) * (z₃ - z₂) := by ring
  calc ‖z₁ - z₂‖ * ‖z₃ - z₄‖ = ‖(z₁ - z₂) * (z₃ - z₄)‖ := (norm_mul _ _).symm
    _ = ‖(z₁ - z₃) * (z₂ - z₄) + (z₁ - z₄) * (z₃ - z₂)‖ := by rw [h]
    _ ≤ ‖(z₁ - z₃) * (z₂ - z₄)‖ + ‖(z₁ - z₄) * (z₃ - z₂)‖ := norm_add_le _ _
    _ = ‖z₁ - z₃‖ * ‖z₂ - z₄‖ + ‖z₁ - z₄‖ * ‖z₃ - z₂‖ := by rw [norm_mul, norm_mul]

theorem cnorm_mk (x y : ℝ) : ‖(⟨x, y⟩ : ℂ)‖ = Real.sqrt (x ^ 2 + y ^ 2) :=
  Complex.norm_eq_sqrt_sq_add_sq _

theorem cmk_sub (a b c d : ℝ) : (⟨a, b⟩ : ℂ) - ⟨c, d⟩ = ⟨a - c, b - d⟩ := Complex.ext rfl rfl

theorem sqrt_eq_of_eq_sq {v r : ℝ} (hr : 0 ≤ r) (h : v = r ^ 2) : Real.sqrt v = r := by
  rw [h, Real.sqrt_sq hr]

theorem le_of_sq_le_sq' {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  nlinarith [sq_nonneg (a - b)]

/-- **Comparison coordinates** of a triangle with sides `L > 0`, `α`, `β`: a point `(x, y)`, `y ≥ 0`,
at distance `α` from `0` and `β` from `(L, 0)`. -/
theorem exists_tri_coords {L α β : ℝ} (hL : 0 < L) (h1 : α ≤ β + L) (h2 : β ≤ α + L)
    (h3 : L ≤ α + β) :
    ∃ x y : ℝ, 0 ≤ y ∧ x ^ 2 + y ^ 2 = α ^ 2 ∧ (x - L) ^ 2 + y ^ 2 = β ^ 2 := by
  set x := (α ^ 2 - β ^ 2 + L ^ 2) / (2 * L) with hx
  have hLne : L ≠ 0 := hL.ne'
  have h2x : 2 * L * x = α ^ 2 - β ^ 2 + L ^ 2 := by rw [hx]; field_simp
  have hkey : α ^ 2 - x ^ 2 =
      ((β - α + L) * (β + α - L) * ((α + L - β) * (α + L + β))) / (4 * L ^ 2) := by
    rw [hx]; field_simp; ring
  have hnn : 0 ≤ α ^ 2 - x ^ 2 := by
    rw [hkey]
    refine div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith))
      (mul_nonneg (by linarith) (by linarith))) (by positivity)
  refine ⟨x, Real.sqrt (α ^ 2 - x ^ 2), Real.sqrt_nonneg _, ?_, ?_⟩
  · rw [Real.sq_sqrt hnn]; ring
  · rw [Real.sq_sqrt hnn]; linear_combination (-1 : ℝ) * h2x

/-- If `ā = (xa, ya)` (`ya ≥ 0`) and `b̄ = (xb, -yb)` (`yb ≥ 0`) and the line `āb̄` crosses the real
axis at a negative abscissa (`xa yb + xb ya < 0`), then `γ xa + α xb ≤ 0` with `α = |ā|`,
`γ = |b̄|` (the angle at `0` is reflex). -/
theorem reflex_of_cross_neg {xa ya xb yb α γ : ℝ} (hya : 0 ≤ ya) (hyb : 0 ≤ yb) (hα : 0 ≤ α)
    (hγ : 0 ≤ γ) (ha : xa ^ 2 + ya ^ 2 = α ^ 2) (hb : xb ^ 2 + yb ^ 2 = γ ^ 2)
    (hs : xa * yb + xb * ya < 0) : γ * xa + α * xb ≤ 0 := by
  rcases le_or_gt 0 xa with hxa | hxa <;> rcases le_or_gt 0 xb with hxb | hxb
  · nlinarith [mul_nonneg hxa hyb, mul_nonneg hxb hya]
  · -- `xa ≥ 0 > xb`: `γ xa ≤ -α xb`
    have h1 : 0 ≤ yb * xa := mul_nonneg hyb hxa
    have h2 : yb * xa < -(xb * ya) := by linarith
    have hsq : (yb * xa) ^ 2 ≤ (xb * ya) ^ 2 := by nlinarith
    have hsq' : (γ * xa) ^ 2 ≤ (-(α * xb)) ^ 2 := by
      have e1 : (γ * xa) ^ 2 = (xb ^ 2 + yb ^ 2) * xa ^ 2 := by rw [mul_pow, ← hb]
      have e2 : (-(α * xb)) ^ 2 = (xa ^ 2 + ya ^ 2) * xb ^ 2 := by rw [neg_sq, mul_pow, ← ha]
      rw [e1, e2]; nlinarith [hsq]
    have := le_of_sq_le_sq' (by nlinarith) hsq'
    linarith
  · -- `xb ≥ 0 > xa`: `α xb ≤ -γ xa`
    have h1 : 0 ≤ xb * ya := mul_nonneg hxb hya
    have h2 : xb * ya < -(xa * yb) := by linarith
    have hsq : (xb * ya) ^ 2 ≤ (xa * yb) ^ 2 := by nlinarith
    have hsq' : (α * xb) ^ 2 ≤ (-(γ * xa)) ^ 2 := by
      have e1 : (α * xb) ^ 2 = (xa ^ 2 + ya ^ 2) * xb ^ 2 := by rw [mul_pow, ← ha]
      have e2 : (-(γ * xa)) ^ 2 = (xb ^ 2 + yb ^ 2) * xa ^ 2 := by rw [neg_sq, mul_pow, ← hb]
      rw [e1, e2]; nlinarith [hsq]
    have := le_of_sq_le_sq' (by nlinarith) hsq'
    linarith
  · nlinarith [mul_nonneg hγ (le_of_lt (neg_pos.2 hxa)), mul_nonneg hα (le_of_lt (neg_pos.2 hxb))]

/-- **Reflex case**: if `γ xa + α xb ≤ 0` (the planar quadrilateral `ā 0 b̄ L` is reflex at `0`),
then `(α + γ) L ≤ αδ + βγ`: Ptolemy for `ā`, `b̄' = -(γ/α) ā`, `0`, `L`. -/
theorem reflex_bound {L α β γ δ xa ya xb yb : ℝ} (hL : 0 < L) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (ha1 : xa ^ 2 + ya ^ 2 = α ^ 2) (ha2 : (xa - L) ^ 2 + ya ^ 2 = β ^ 2)
    (hb1 : xb ^ 2 + yb ^ 2 = γ ^ 2) (hb2 : (xb - L) ^ 2 + yb ^ 2 = δ ^ 2)
    (hsign : γ * xa + α * xb ≤ 0) : (α + γ) * L ≤ α * δ + β * γ := by
  rcases eq_or_lt_of_le hα with h0 | hpos
  · -- `α = 0`: `ā = 0` and `β = L`
    rw [← h0] at ha1 ⊢
    have hxa : xa = 0 := by nlinarith [sq_nonneg xa, sq_nonneg ya]
    have hya : ya = 0 := by nlinarith [sq_nonneg xa, sq_nonneg ya]
    rw [hxa, hya] at ha2
    have hβL : β = L := by nlinarith
    rw [hβL]; nlinarith
  · set k := γ / α with hk
    have hk0 : 0 ≤ k := div_nonneg hγ hα
    have hkα : k * α = γ := by rw [hk]; field_simp
    have hP := complex_ptolemy ⟨xa, ya⟩ ⟨-(k * xa), -(k * ya)⟩ ⟨0, 0⟩ ⟨L, 0⟩
    simp only [cmk_sub, cnorm_mk] at hP
    have n12 : Real.sqrt ((xa - -(k * xa)) ^ 2 + (ya - -(k * ya)) ^ 2) = α + γ := by
      apply sqrt_eq_of_eq_sq (by linarith)
      rw [← hkα]
      have : (xa - -(k * xa)) ^ 2 + (ya - -(k * ya)) ^ 2 = (1 + k) ^ 2 * (xa ^ 2 + ya ^ 2) := by
        ring
      rw [this, ha1]; ring
    have n34 : Real.sqrt ((0 - L) ^ 2 + (0 - 0) ^ 2) = L :=
      sqrt_eq_of_eq_sq hL.le (by ring)
    have n13 : Real.sqrt ((xa - 0) ^ 2 + (ya - 0) ^ 2) = α :=
      sqrt_eq_of_eq_sq hα (by rw [← ha1]; ring)
    have n14 : Real.sqrt ((xa - L) ^ 2 + (ya - 0) ^ 2) = β :=
      sqrt_eq_of_eq_sq hβ (by rw [← ha2]; ring)
    have n32 : Real.sqrt ((0 - -(k * xa)) ^ 2 + (0 - -(k * ya)) ^ 2) = γ := by
      apply sqrt_eq_of_eq_sq hγ
      rw [← hkα]
      have : (0 - -(k * xa)) ^ 2 + (0 - -(k * ya)) ^ 2 = k ^ 2 * (xa ^ 2 + ya ^ 2) := by ring
      rw [this, ha1]; ring
    have n24 : Real.sqrt ((-(k * xa) - L) ^ 2 + (-(k * ya) - 0) ^ 2) ≤ δ := by
      rw [Real.sqrt_le_left hδ]
      -- `|b̄' - L|² = γ² + 2Lγ xa/α + L² ≤ γ² - 2L xb + L² = δ²`
      have e : (-(k * xa) - L) ^ 2 + (-(k * ya) - 0) ^ 2 =
          k ^ 2 * (xa ^ 2 + ya ^ 2) + 2 * L * (k * xa) + L ^ 2 := by ring
      rw [e, ha1, ← hb2]
      have hkxa : k * xa ≤ -xb := by
        have : α * (k * xa) ≤ α * (-xb) := by
          have : α * (k * xa) = γ * xa := by rw [← hkα]; ring
          nlinarith
        exact le_of_mul_le_mul_left this hpos
      have hkα2 : k ^ 2 * α ^ 2 = xb ^ 2 + yb ^ 2 := by rw [hb1, ← hkα]; ring
      nlinarith
    rw [n12, n34, n13, n14, n32] at hP
    have := mul_le_mul_of_nonneg_left n24 hα
    linarith

/-- **The planar case analysis.**  With `ā = (xa, ya)` and `b̄ = (xb, -yb)` as above, either some
point `x ∈ [0, L]` of the real axis satisfies `|ā - x| + |x - b̄| ≤ |ā - b̄|`, or
`(α + γ) L ≤ αδ + βγ`, or `(β + δ) L ≤ αδ + βγ`. -/
theorem planar_ptolemy_cases {L α β γ δ xa ya xb yb : ℝ} (hL : 0 < L) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hya : 0 ≤ ya) (hyb : 0 ≤ yb)
    (ha1 : xa ^ 2 + ya ^ 2 = α ^ 2) (ha2 : (xa - L) ^ 2 + ya ^ 2 = β ^ 2)
    (hb1 : xb ^ 2 + yb ^ 2 = γ ^ 2) (hb2 : (xb - L) ^ 2 + yb ^ 2 = δ ^ 2) :
    (∃ x ∈ Icc (0 : ℝ) L, Real.sqrt ((xa - x) ^ 2 + ya ^ 2) + Real.sqrt ((xb - x) ^ 2 + yb ^ 2) ≤
        Real.sqrt ((xa - xb) ^ 2 + (ya + yb) ^ 2)) ∨
      (α + γ) * L ≤ α * δ + β * γ ∨ (β + δ) * L ≤ α * δ + β * γ := by
  by_cases hI : γ * xa + α * xb ≤ 0
  · exact Or.inr (Or.inl (reflex_bound hL hα hβ hγ hδ ha1 ha2 hb1 hb2 hI))
  by_cases hII : δ * (L - xa) + β * (L - xb) ≤ 0
  · -- mirror `x ↦ L - x`: roles `α ↔ β`, `γ ↔ δ`
    refine Or.inr (Or.inr ?_)
    have := reflex_bound (α := β) (β := α) (γ := δ) (δ := γ) (xa := L - xa) (ya := ya)
      (xb := L - xb) (yb := yb) hL hβ hα hδ hγ (by rw [← ha2]; ring) (by rw [← ha1]; ring)
      (by rw [← hb2]; ring) (by rw [← hb1]; ring) hII
    linarith
  push_neg at hI hII
  refine Or.inl ?_
  -- the crossing abscissa lies in `[0, L]`
  have hs0 : 0 ≤ xa * yb + xb * ya := by
    by_contra h
    push_neg at h
    exact absurd (reflex_of_cross_neg hya hyb hα hγ ha1 hb1 h) (not_le.2 hI)
  have hsL : 0 ≤ (L - xa) * yb + (L - xb) * ya := by
    by_contra h
    push_neg at h
    exact absurd (reflex_of_cross_neg hya hyb hβ hδ (by rw [← ha2]; ring) (by rw [← hb2]; ring) h)
      (not_le.2 hII)
  rcases eq_or_lt_of_le (add_nonneg hya hyb) with hW | hW
  · -- degenerate: both points on the real axis
    have hya0 : ya = 0 := by linarith
    have hyb0 : yb = 0 := by linarith
    subst hya0 hyb0
    have hmax : 0 < max xa xb := by
      by_contra h
      push_neg at h
      have h1 : xa ≤ 0 := le_trans (le_max_left _ _) h
      have h2 : xb ≤ 0 := le_trans (le_max_right _ _) h
      nlinarith [mul_nonneg hγ (neg_nonneg.2 h1), mul_nonneg hα (neg_nonneg.2 h2)]
    have hmin : min xa xb < L := by
      by_contra h
      push_neg at h
      have h1 : L ≤ xa := le_trans h (min_le_left _ _)
      have h2 : L ≤ xb := le_trans h (min_le_right _ _)
      nlinarith [mul_nonneg hδ (sub_nonneg.2 h1), mul_nonneg hβ (sub_nonneg.2 h2)]
    set x := max (min xa xb) 0 with hxdef
    have hx1 : min xa xb ≤ x := le_max_left _ _
    have hx2 : x ≤ max xa xb := max_le min_le_max hmax.le
    have key : |xa - x| + |xb - x| = |xa - xb| := by
      rcases le_total xa xb with hab | hab
      · rw [min_eq_left hab] at hx1
        rw [max_eq_right hab] at hx2
        rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
        ring
      · rw [min_eq_right hab] at hx1
        rw [max_eq_left hab] at hx2
        rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
        ring
    have e : ∀ u : ℝ, Real.sqrt (u ^ 2 + (0 : ℝ) ^ 2) = |u| := fun u => by
      rw [show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero, Real.sqrt_sq_eq_abs]
    refine ⟨x, ⟨le_max_right _ _, max_le hmin.le hL.le⟩, ?_⟩
    rw [show (0 : ℝ) + 0 = 0 by ring, e, e, e, key]
  · -- generic: `x = (xa yb + xb ya)/(ya + yb)`
    set W := ya + yb with hWdef
    set x := (xa * yb + xb * ya) / W with hx
    have hWne : W ≠ 0 := hW.ne'
    refine ⟨x, ⟨div_nonneg hs0 hW.le, ?_⟩, ?_⟩
    · rw [div_le_iff₀ hW]; linarith
    · set D := Real.sqrt ((xa - xb) ^ 2 + (ya + yb) ^ 2) with hD
      have hD0 : 0 ≤ D := Real.sqrt_nonneg _
      have hDsq : D ^ 2 = (xa - xb) ^ 2 + W ^ 2 := by rw [hD, Real.sq_sqrt (by positivity)]
      have e1 : Real.sqrt ((xa - x) ^ 2 + ya ^ 2) = ya * D / W := by
        apply sqrt_eq_of_eq_sq (div_nonneg (mul_nonneg hya hD0) hW.le)
        have : xa - x = ya * (xa - xb) / W := by rw [hx]; field_simp; ring
        rw [this, div_pow, div_pow, mul_pow, mul_pow, hDsq]; field_simp
      have e2 : Real.sqrt ((xb - x) ^ 2 + yb ^ 2) = yb * D / W := by
        apply sqrt_eq_of_eq_sq (div_nonneg (mul_nonneg hyb hD0) hW.le)
        have : xb - x = yb * (xb - xa) / W := by rw [hx]; field_simp; ring
        rw [this, div_pow, div_pow, mul_pow, mul_pow, hDsq]; field_simp; ring
      rw [e1, e2, ← add_div, ← add_mul, ← hWdef, mul_div_cancel_left₀ D hWne]

/-- **Planar Ptolemy** for `ā = (xa, ya)`, `b̄ = (xb, -yb)`, `c̄ = 0`, `ē = (L, 0)`:
`|ā - b̄| L ≤ αδ + βγ`. -/
theorem planar_ptolemy_D {L α β γ δ xa ya xb yb : ℝ} (hL : 0 < L) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (ha1 : xa ^ 2 + ya ^ 2 = α ^ 2) (ha2 : (xa - L) ^ 2 + ya ^ 2 = β ^ 2)
    (hb1 : xb ^ 2 + yb ^ 2 = γ ^ 2) (hb2 : (xb - L) ^ 2 + yb ^ 2 = δ ^ 2) :
    Real.sqrt ((xa - xb) ^ 2 + (ya + yb) ^ 2) * L ≤ α * δ + β * γ := by
  have hP := complex_ptolemy ⟨xa, ya⟩ ⟨xb, -yb⟩ ⟨0, 0⟩ ⟨L, 0⟩
  simp only [cmk_sub, cnorm_mk] at hP
  have n12 : Real.sqrt ((xa - xb) ^ 2 + (ya - -yb) ^ 2) =
      Real.sqrt ((xa - xb) ^ 2 + (ya + yb) ^ 2) := by
    congr 1; ring
  have n34 : Real.sqrt ((0 - L) ^ 2 + (0 - 0) ^ 2) = L := sqrt_eq_of_eq_sq hL.le (by ring)
  have n13 : Real.sqrt ((xa - 0) ^ 2 + (ya - 0) ^ 2) = α :=
    sqrt_eq_of_eq_sq hα (by rw [← ha1]; ring)
  have n24 : Real.sqrt ((xb - L) ^ 2 + (-yb - 0) ^ 2) = δ :=
    sqrt_eq_of_eq_sq hδ (by rw [← hb2]; ring)
  have n14 : Real.sqrt ((xa - L) ^ 2 + (ya - 0) ^ 2) = β :=
    sqrt_eq_of_eq_sq hβ (by rw [← ha2]; ring)
  have n32 : Real.sqrt ((0 - xb) ^ 2 + (0 - -yb) ^ 2) = γ :=
    sqrt_eq_of_eq_sq hγ (by rw [← hb1]; ring)
  rw [n12, n34, n13, n24, n14, n32] at hP
  exact hP

/-! ### CAT(0) spaces are Ptolemaic -/

/-- **CAT(0) ⇒ Ptolemaic** [FLS07, Theorem 1.3]: in a CAT(0) space,
`d(a,b) d(c,e) ≤ d(a,c) d(b,e) + d(a,e) d(b,c)` for all `a, b, c, e`. -/
theorem cat0_Ptolemaic : CAT0_Ptolemaic.{u} := by
  intro X _ hX a b c e
  rcases eq_or_lt_of_le (dist_nonneg (x := c) (y := e)) with hL0 | hLpos
  · rw [← hL0, mul_zero]; positivity
  set L := dist c e with hLdef
  -- triangle inequalities
  have ta1 : dist a c ≤ dist a e + L := by
    have := dist_triangle a e c; rw [dist_comm e c] at this; linarith
  have ta2 : dist a e ≤ dist a c + L := dist_triangle a c e
  have ta3 : L ≤ dist a c + dist a e := by
    have := dist_triangle c a e; rw [dist_comm c a] at this; linarith
  have tb1 : dist b c ≤ dist b e + L := by
    have := dist_triangle b e c; rw [dist_comm e c] at this; linarith
  have tb2 : dist b e ≤ dist b c + L := dist_triangle b c e
  have tb3 : L ≤ dist b c + dist b e := by
    have := dist_triangle c b e; rw [dist_comm c b] at this; linarith
  obtain ⟨xa, ya, hya, ha1, ha2⟩ := exists_tri_coords hLpos ta1 ta2 ta3
  obtain ⟨xb, yb, hyb, hb1, hb2⟩ := exists_tri_coords hLpos tb1 tb2 tb3
  have hPD := planar_ptolemy_D hLpos dist_nonneg dist_nonneg dist_nonneg dist_nonneg ha1 ha2 hb1 hb2
  rcases planar_ptolemy_cases hLpos dist_nonneg dist_nonneg dist_nonneg dist_nonneg hya hyb ha1 ha2
      hb1 hb2 with ⟨x, hx, hsum⟩ | h2 | h3
  · -- the point `p` at abscissa `x` on the geodesic `[c, e]`
    obtain ⟨g, hg⟩ := hX.1 c e
    set t := x / L with ht
    have htI : t ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hx.1 hLpos.le, (div_le_one hLpos).2 hx.2⟩
    have htL : t * L = x := by rw [ht]; field_simp
    set p := g (t * dist c e) with hp
    have sa := cat0_stewart X hX c e a g hg t htI
    have sb := cat0_stewart X hX c e b g hg t htI
    rw [← hp] at sa sb
    have ia : (1 - t) * dist a c ^ 2 + t * dist a e ^ 2 - t * (1 - t) * dist c e ^ 2 =
        (xa - x) ^ 2 + ya ^ 2 := by
      rw [← ha1, ← ha2, ← htL]; ring
    have ib : (1 - t) * dist b c ^ 2 + t * dist b e ^ 2 - t * (1 - t) * dist c e ^ 2 =
        (xb - x) ^ 2 + yb ^ 2 := by
      rw [← hb1, ← hb2, ← htL]; ring
    rw [ia] at sa
    rw [ib] at sb
    have da : dist a p ≤ Real.sqrt ((xa - x) ^ 2 + ya ^ 2) := Real.le_sqrt_of_sq_le sa
    have db : dist b p ≤ Real.sqrt ((xb - x) ^ 2 + yb ^ 2) := Real.le_sqrt_of_sq_le sb
    have hab : dist a b ≤ Real.sqrt ((xa - xb) ^ 2 + (ya + yb) ^ 2) := by
      have := dist_triangle a p b
      rw [dist_comm p b] at this
      linarith
    calc dist a b * L ≤ Real.sqrt ((xa - xb) ^ 2 + (ya + yb) ^ 2) * L :=
          mul_le_mul_of_nonneg_right hab hLpos.le
      _ ≤ _ := hPD
  · have hab : dist a b ≤ dist a c + dist b c := by
      have := dist_triangle a c b; rw [dist_comm c b] at this; exact this
    calc dist a b * L ≤ (dist a c + dist b c) * L := mul_le_mul_of_nonneg_right hab hLpos.le
      _ ≤ _ := h2
  · have hab : dist a b ≤ dist a e + dist b e := by
      have := dist_triangle a e b; rw [dist_comm e b] at this; exact this
    calc dist a b * L ≤ (dist a e + dist b e) * L := mul_le_mul_of_nonneg_right hab hLpos.le
      _ ≤ _ := h3

end CapsetPaper.Geom

end

#print axioms CapsetPaper.Geom.cat0_Ptolemaic
