import DeepMetric

/-! # The low and high depth estimates for a transverse width bound -/
noncomputable section
namespace Balanced.Deep

theorem low_estimate (W t ρ : ℝ) (hw : 0 ≤ W) (ht : 0 ≤ t) (hr : 1/2 ≤ ρ)
    (hl : 3*(1-ρ)*t ≤ 2*W) : W^2+t^2 ≤ (W+ρ*t)^2 := by
  have h : (1-ρ^2)*t ≤ 2*ρ*W := by
    linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ 1+ρ by linarith),
      mul_nonneg (show 0 ≤ 2*ρ-1 by linarith) hw]
  linarith only [mul_le_mul_of_nonneg_right h ht]

theorem high_estimate (W a ρ : ℝ) (hw : 0 ≤ W) (hr : 1/2 ≤ ρ) (hr' : ρ ≤ 1)
    (hh : 2*W ≤ 3*(1-ρ)*a) : (1+ρ)*W^2 ≤ 2*(1-ρ)*a^2 := by
  have h : 9*(1-ρ^2) ≤ 8 := by
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hr 2]
  have he := pow_le_pow_left₀ (by positivity : 0 ≤ 2*W) hh 2
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ 1+ρ by linarith),
    mul_le_mul_of_nonneg_right h (mul_nonneg (sub_nonneg.mpr hr') (sq_nonneg a))]

private theorem angle_sorted (a b U V D W ρ : ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hr : 0 ≤ ρ) (hr' : ρ ≤ 1)
    (hu : a ≤ U) (hv : b ≤ V) (hU : U^2 ≤ a^2+W^2)
    (hD : D^2 ≤ (a-b)^2+W^2) (hh : (1+ρ)*W^2 ≤ 2*(1-ρ)*a^2) :
    2*ρ*U*V ≤ U^2+V^2-D^2 := by
  have hb := ha.trans hab
  have h₁ := pow_le_pow_left₀ ha hu 2
  have h₂ := pow_le_pow_left₀ hb hv 2
  rcases ha.eq_or_lt with h|h
  · subst a
    have hw : W = 0 := by
      nlinarith only [hh, mul_nonneg hr (sq_nonneg W), sq_nonneg W]
    subst W
    have hz : U = 0 := by nlinarith only [hU,sq_nonneg U]
    subst U
    linarith only [hD,h₂]
  apply le_of_mul_le_mul_left _ (mul_pos h (h.trans_le hab))
  have h₃ : 0 ≤ b-ρ*a := sub_nonneg.mpr ((mul_le_of_le_one_left ha hr').trans hab)
  linarith only [mul_nonneg hr (sq_nonneg (b*U-a*V)),
    mul_le_mul_of_nonneg_left hD (mul_nonneg ha hb),
    mul_le_mul_of_nonneg_left hh (sq_nonneg b),
    mul_le_mul_of_nonneg_left h₁ (mul_nonneg ha hb),
    mul_le_mul_of_nonneg_left h₂ (mul_nonneg ha h₃),
    mul_le_mul_of_nonneg_left hU (mul_nonneg hr (sq_nonneg b)),
    mul_nonneg (mul_nonneg hb (sub_nonneg.mpr hab)) (sq_nonneg W)]

theorem angle_bound (a b U V D W ρ : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : 0 ≤ W) (hr : 1/2 ≤ ρ) (hr' : ρ ≤ 1)
    (hu : a ≤ U) (hv : b ≤ V) (hU : U^2 ≤ a^2+W^2) (hV : V^2 ≤ b^2+W^2)
    (hD : D^2 ≤ (a-b)^2+W^2) (hh : 2*W ≤ 3*(1-ρ)*a) (hh' : 2*W ≤ 3*(1-ρ)*b) :
    2*ρ*U*V ≤ U^2+V^2-D^2 := by
  have hρ : 0 ≤ ρ := by linarith only [hr]
  rcases le_total a b with h|h
  · exact angle_sorted _ _ _ _ _ _ _ ha h hρ hr' hu hv hU hD
      (high_estimate W a ρ hw hr hr' hh)
  · rw [sub_sq_comm a b] at hD
    linarith only [angle_sorted _ _ _ _ _ _ _ hb h hρ hr' hv hu hV hD
      (high_estimate W b ρ hw hr hr' hh')]

/-- Transverse widths do not increase along a comparison segment if the
depth function is concave and 1-Lipschitz. -/
theorem interpolate (x y z T U V D W t : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hz : (1-t)*x+t*y ≤ z) (hd : (x-y)^2 ≤ D^2)
    (hu : U^2 ≤ x^2+W^2) (hv : V^2 ≤ y^2+W^2)
    (hT : T^2 ≤ (1-t)*U^2+t*V^2-t*(1-t)*D^2) :
    T^2 ≤ z^2+W^2 := by
  have he := sub_nonneg.mpr ht'
  have h₀ := add_nonneg (mul_nonneg he hx) (mul_nonneg ht hy)
  linarith only [pow_le_pow_left₀ h₀ hz 2,hT,mul_le_mul_of_nonneg_left hd (mul_nonneg ht he),
    mul_le_mul_of_nonneg_left hu he,mul_le_mul_of_nonneg_left hv ht]

#print axioms angle_bound
#print axioms interpolate
end Balanced.Deep
