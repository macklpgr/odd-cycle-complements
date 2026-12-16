import StripData

/-!
# Scalar estimates for a projection strip

A quadratic interpolation identity replaces a concavity argument. The second
part controls the angular span using only dot products and determinants.
-/
noncomputable section
namespace Balanced

def cutFactor : ℝ := Real.sqrt 3 / 2

theorem cut_pos : 0 < cutFactor := by unfold cutFactor; positivity

theorem cut_sq : cutFactor^2 = 3/4 := by
  unfold cutFactor
  rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  norm_num

theorem cut_le : cutFactor ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [cut_sq]
  norm_num

theorem interpolate_square (A W ρ L t : ℝ) (hρ : ρ^2 ≤ 1)
    (ht : 0 ≤ t) (htL : t ≤ L) (h0 : W^2 ≤ A^2)
    (h1 : W^2 + L^2 ≤ (A+ρ*L)^2) :
    W^2 + t^2 ≤ (A+ρ*t)^2 := by
  rcases (ht.trans htL).eq_or_lt with h|h
  · have ht0 : t = 0 := by linarith only [ht, htL, h]
    simpa only [ht0, mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0)] using h0
  apply le_of_mul_le_mul_left _ h
  have hA := mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr htL)
  have hB := mul_le_mul_of_nonneg_left h1 ht
  have hC := mul_nonneg (sub_nonneg.mpr hρ)
    (mul_nonneg h.le (mul_nonneg ht (sub_nonneg.mpr htL)))
  linarith only [hA,hB,hC]

section Low
variable {m : ℕ} {K r ρ : ℝ}

theorem StripBounds.depth (h : StripBounds m K r ρ) : 1 ≤ K :=
  (le_add_of_nonneg_right (mul_nonneg h.ρ0 (Real.sqrt_nonneg _))).trans h.atZero

theorem StripBounds.low_square (h : StripBounds m K r ρ) (W t : ℝ) (hw : 0 ≤ W)
    (ht : 0 ≤ t) (hcut : t ≤ cutFactor * W) :
    W^2 + t^2 ≤ ((K-ρ*Real.sqrt (K^2+1))*W + ρ*t)^2 := by
  have hρ : ρ^2 ≤ 1 := by simpa only [one_pow] using
    ((sq_le_sq₀ h.ρ0 zero_le_one).2 h.ρ1)
  apply interpolate_square _ _ _ _ _ hρ ht hcut
  · have h₀ : W ≤ (K-ρ*Real.sqrt (K^2+1))*W := by
      linarith only [mul_le_mul_of_nonneg_right h.atZero hw]
    exact (sq_le_sq₀ hw (hw.trans h₀)).2 h₀
  · have h₁ : Real.sqrt 7/2 * W ≤ (K-ρ*Real.sqrt (K^2+1))*W + ρ*(cutFactor*W) := by
      unfold cutFactor
      linarith only [mul_le_mul_of_nonneg_right h.atTop hw]
    have h₂ : W^2 + (cutFactor*W)^2 = (Real.sqrt 7/2*W)^2 := by
      rw [mul_pow, cut_sq, mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7)]
      ring
    have h₃ : 0 ≤ Real.sqrt 7/2 * W := by positivity
    rw [h₂]
    exact (sq_le_sq₀ h₃ (h₃.trans h₁)).2 h₁

theorem StripBounds.low_linear (h : StripBounds m K r ρ) (W t D : ℝ) (hw : 0 ≤ W)
    (ht : 0 ≤ t) (hcut : t ≤ cutFactor * W) (hD : K*W ≤ D) :
    ∃ A B : ℝ, W^2+t^2 ≤ A^2 ∧ 0 ≤ A ∧ W^2+(K*W)^2 ≤ B^2 ∧ 0 ≤ B ∧
      0 ≤ D-A ∧ ρ*(B+D-K*W-t) ≤ D-A := by
  let R := Real.sqrt (K^2+1)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hs : R^2 = K^2+1 := Real.sq_sqrt (by positivity)
  have hr : K ≤ R := le_of_sq_le_sq (by linarith only [hs]) hR
  have htR : t ≤ R*W :=
    hcut.trans (mul_le_mul_of_nonneg_right ((cut_le.trans h.depth).trans hr) hw)
  refine ⟨(K-ρ*R)*W+ρ*t, R*W, h.low_square W t hw ht hcut, ?_, ?_,
    mul_nonneg hR hw, ?_, ?_⟩
  · have h0 : 1 ≤ K-ρ*R := by unfold R; linarith only [h.atZero]
    exact add_nonneg (mul_nonneg (zero_le_one.trans h0) hw) (mul_nonneg h.ρ0 ht)
  · rw [mul_pow R, hs, mul_pow K]
    linarith only
  · linarith only [mul_le_mul_of_nonneg_left htR h.ρ0,hD]
  · linarith only [mul_nonneg (sub_nonneg.mpr h.ρ1) (sub_nonneg.mpr hD)]

/-- A horizontal shift outside the strip costs at most its length. -/
theorem shifted_bound (D A X W R : ℝ) (ha : 0 ≤ A) (hr : 0 ≤ R)
    (hD : D^2 ≤ (A+X)^2 + W^2) (hR : W^2+X^2 ≤ R^2) : D ≤ A+R := by
  have hx : X ≤ R := le_of_sq_le_sq (by linarith only [hR,sq_nonneg W]) hr
  apply le_of_sq_le_sq _ (add_nonneg ha hr)
  linarith only [hD,hR,mul_le_mul_of_nonneg_left hx ha]

end Low

section High

theorem det_one_side (a b s t W : ℝ) (ha : 0 ≤ a) (hab : a ≤ b)
    (hs : |s| ≤ W) (hst : |s-t| ≤ W) :
    |s*b-t*a| ≤ W*b := by
  have h₁ := abs_le.mp hs
  have h₂ := abs_le.mp hst
  apply abs_le.mpr
  constructor
  · linarith only [mul_le_mul_of_nonneg_right h₁.1 (sub_nonneg.mpr hab),
      mul_le_mul_of_nonneg_right h₂.1 ha]
  · linarith only [mul_le_mul_of_nonneg_right h₁.2 (sub_nonneg.mpr hab),
      mul_le_mul_of_nonneg_right h₂.2 ha]

theorem det_bound (a b s t W : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hxa : cutFactor*W ≤ a) (hxb : cutFactor*W ≤ b)
    (hs : |s| ≤ W) (ht : |t| ≤ W) (hst : |s-t| ≤ W) :
    3*(s*b-t*a)^2 ≤ 4*(a*b)^2 := by
  have h : cutFactor * |s*b-t*a| ≤ a*b := by
    rcases le_total a b with hab|hab
    · have hh := det_one_side a b s t W ha.le hab hs hst
      linarith only [mul_le_mul_of_nonneg_left hh cut_pos.le, mul_le_mul_of_nonneg_right hxa hb.le]
    · rw [abs_sub_comm] at hst
      have hh := det_one_side b a t s W hb.le hab ht hst
      rw [abs_sub_comm] at hh
      linarith only [mul_le_mul_of_nonneg_left hh cut_pos.le, mul_le_mul_of_nonneg_right hxb ha.le]
  have hs' := (sq_le_sq₀ (mul_nonneg cut_pos.le (abs_nonneg _))
    (mul_nonneg ha.le hb.le)).2 h
  rw [mul_pow,cut_sq,sq_abs] at hs'
  linarith only [hs']

theorem dot_bound (a b s t : ℝ) (ha : 0 < a) (hb : 0 < b)
    (h : 3*(s*b-t*a)^2 ≤ 4*(a*b)^2) :
    0 ≤ a*b+s*t ∧ (a^2+s^2)*(b^2+t^2) ≤ 4*(a*b+s*t)^2 := by
  have hp := mul_pos ha hb
  have hl : 2*(a*b) ≤ 3*(a*b+s*t) := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [h, sq_nonneg (s*b+t*a)]
  have hn : 0 ≤ a*b+s*t := by linarith only [hp,hl]
  refine ⟨hn, ?_⟩
  have hq := (sq_le_sq₀ (by positivity) (by positivity)).2 hl
  linarith only [hq,h]

#print axioms StripBounds.low_linear
#print axioms dot_bound
end High
end Balanced
