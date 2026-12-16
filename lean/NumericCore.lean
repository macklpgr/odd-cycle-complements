import Constants
import Strip

/-!
# A polynomial certificate for the projection depth

H is an upper bound on η. The change in the square-root lower bound coming
from Bessel is controlled by H−η using a polynomial identity. To compare
ratios at η and H, we use another finite difference of squares. There is
no floating point evaluation, derivative of a ratio or division by η.
-/
noncomputable section
namespace OddCycle.Numeric

/-- One row of projection estimates. All fields will be rational checks. -/
structure Row (H ε C s f K : ℝ) : Prop where
  hpos : 0 < H
  hsmall : H ≤ 0.065
  fmin : 0.9 ≤ f
  fmax : f ≤ 1
  fbound : (1-2*H)*f^2 ≤ 1-H-ε
  gap : 2*H ≤ f-s
  room : s < C
  depth : 0 ≤ K
  level : 4*K^2*H ≤ 1-H
  ratio : 4*K^2*H*(C-s)^2 ≤ (1-H)*(f-s)^2

variable {H ε C s f K : ℝ} (row : Row H ε C s f K)

include row in
theorem shift_bound {η e : ℝ} (hη₀ : 0 ≤ η) (hη : η ≤ H) (he : e ≤ ε) :
    (1-2*η)*(f-(H-η))^2 ≤ 1-η-e := by
  have hf : f^2 ≤ 1 := by
    have h := (sq_le_sq₀ (show 0 ≤ f by linarith only [row.fmin]) zero_le_one).2 row.fmax
    simpa only [one_pow] using h
  have h₁ : 0.8 ≤ 1-2*η := by linarith only [hη,row.hsmall]
  have h₂ : 1.7 ≤ 2*f-(H-η) := by linarith only [row.fmin,row.hsmall,hη₀]
  have h₃ := mul_le_mul h₁ h₂ (by norm_num) (by linarith only [h₁])
  have hc : 0 ≤ 1-2*f^2+(1-2*η)*(2*f-(H-η)) := by linarith only [h₃,hf]
  linarith only [row.fbound,he,mul_nonneg (sub_nonneg.mpr hη) hc]

include row in
theorem ratio_shift {η : ℝ} (hη : η ≤ H) :
    η*(f-s)^2 ≤ H*(f-s-(H-η))^2 := by
  have hd : 0 ≤ f-s := by linarith only [row.hpos,row.gap]
  have h₁ := mul_nonneg (sub_nonneg.mpr hη) (mul_nonneg hd (sub_nonneg.mpr row.gap))
  have h₂ := mul_nonneg row.hpos.le (sq_nonneg (H-η))
  linarith only [h₁,h₂]

include row in
theorem depth_linear {η W T : ℝ} (hη₀ : 0 ≤ η) (hη : η ≤ H)
    (hv : (2*W)^2 ≤ η) (ht : T^2 = 1-η) (ht₀ : 0 ≤ T) :
    4*(C-s)*K*W ≤ T*(f-s-(H-η)) := by
  have hg : 0 ≤ f-s-(H-η) := by linarith only [row.gap,row.hpos,hη₀]
  have h₁ : 0 ≤ 4*K^2*H*(C-s)^2 := by have := row.hpos; positivity
  have h₂ : 0 ≤ 1-H := by linarith only [row.hsmall]
  apply le_of_sq_le_sq _ (mul_nonneg ht₀ hg)
  apply le_of_mul_le_mul_left _ row.hpos
  calc
    H * (4*(C-s)*K*W)^2 ≤ η*(4*K^2*H*(C-s)^2) := by
      linarith only [mul_le_mul_of_nonneg_right hv h₁]
    _ ≤ η*((1-H)*(f-s)^2) := mul_le_mul_of_nonneg_left row.ratio hη₀
    _ ≤ (1-H)*(H*(f-s-(H-η))^2) := by
      linarith only [mul_le_mul_of_nonneg_left (ratio_shift row hη) h₂]
    _ ≤ H*(T*(f-s-(H-η)))^2 := by
      rw [mul_pow T,ht]
      linarith only [mul_nonneg (sub_nonneg.mpr hη)
        (mul_nonneg row.hpos.le (sq_nonneg (f-s-(H-η))))]

variable {m n : ℕ} {η A U X W : ℝ}

include row in
theorem projection_depth (data : ScalarData m n η A U X W)
    (hη : η ≤ H) (he : epsilon m n ≤ ε) (hc : phaseCap n ≤ C)
    (hs₀ : 0 ≤ phaseTail m n) (hs : phaseTail m n ≤ s) : K*W ≤ X := by
  let T := Real.sqrt (1-η)
  have ht₀ : 0 ≤ T := Real.sqrt_nonneg _
  have ht₁ : 0 ≤ 1-η := by linarith only [hη,row.hsmall]
  have ht : T^2 = 1-η := Real.sq_sqrt ht₁
  have ha : T*(f-(H-η)) ≤ A := by
    apply le_of_sq_le_sq _ data.amp
    apply le_of_mul_le_mul_left _ (show 0 < 1-2*η by linarith only [hη,row.hsmall])
    rw [mul_pow T,ht]
    linarith only [data.bessel,mul_le_mul_of_nonneg_left
      (shift_bound row data.nonneg hη he) ht₁]
  have hu : U ≤ T := le_of_sq_le_sq (data.horizontal.trans_eq ht.symm) ht₀
  have hw : 4*K*W ≤ T := by
    apply le_of_sq_le_sq _ ht₀
    rw [ht]
    linarith only [mul_le_mul_of_nonneg_left data.vertical (sq_nonneg K),
      mul_le_mul_of_nonneg_left hη (sq_nonneg K),row.level,hη]
  by_contra! hx
  have hx' : 0 ≤ T-4*X := by linarith only [hw,hx]
  have hlevel : A ≤ s*T + 4*(C-s)*X := by
    linarith only [data.level,mul_le_mul_of_nonneg_left hu hs₀,
      mul_le_mul_of_nonneg_right hc data.depth,mul_le_mul_of_nonneg_right hs hx']
  have hlin := depth_linear row data.nonneg hη data.vertical ht ht₀
  linarith only [ha,hlin,hlevel,mul_lt_mul_of_pos_left hx (sub_pos.mpr row.room)]

/-- A rational upper bound on the determinant forces η below H. -/
theorem eta_from_det (data : ScalarData m n η A U X W) (hm : 8 ≤ m) (hn : n = 2*m+1)
    (hbound : 2*(2*(m:ℝ)-1) ≤
      (((n:ℝ))*(4*(m:ℝ)-1)-2*(2*(m:ℝ)-1)) * (H*(1-H))) : η ≤ H := by
  have h₀ : (8:ℝ) ≤ m := by exact_mod_cast hm
  have h₁ : (n:ℝ) = 2*(m:ℝ)+1 := by exact_mod_cast hn
  have h₂ : 0 ≤ (n:ℝ)*(4*(m:ℝ)-1)-2*(2*(m:ℝ)-1) := by
    rw [h₁]
    linarith only [sq_nonneg ((m:ℝ)-8),h₀]
  by_contra! hη
  have hd : H*(1-H) ≤ η*(1-η) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hη.le)
      (show 0 ≤ 1-H-η by linarith only [hη,data.small])]
  exact (not_le_of_gt data.determinant) (hbound.trans (mul_le_mul_of_nonneg_left hd h₂))

/-- Check a scalar strip row using only rational inequalities and two fixed
square-root enclosures. -/
theorem strip_bounds (m : ℕ) (K r ρ : ℝ) (hr : 0 ≤ r) (hr' : r*((m:ℝ)-1) ≤ 1)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (hb : Balanced.beta m - r ≤ ρ*(1+Balanced.beta m+r)) (hk : 1.323 ≤ K)
    (hz : ρ^2*(K^2+1) ≤ (K-1)^2)
    (hp : ρ^2*(K^2+1) ≤ (K-1.323+0.866*ρ)^2) :
    Balanced.StripBounds m K r ρ := by
  have hx : (ρ*Real.sqrt (K^2+1))^2 = ρ^2*(K^2+1) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  refine ⟨hr,hr',hρ,hρ',hb,?_,?_⟩
  · have h := le_of_sq_le_sq (hx.le.trans hz) (show 0 ≤ K-1 by linarith only [hk])
    linarith only [h]
  · have h₀ : Real.sqrt 7/2 ≤ 1.323 := by
      apply le_of_sq_le_sq _ (by norm_num)
      rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7)]
      norm_num
    have h₁ : 0.866 ≤ Real.sqrt 3/2 := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
      norm_num
    have h := le_of_sq_le_sq (hx.le.trans hp)
      (show 0 ≤ K-1.323+0.866*ρ by linarith only [hk,hρ])
    linarith only [h,h₀,mul_le_mul_of_nonneg_left h₁ hρ]

#print axioms projection_depth
#print axioms eta_from_det
#print axioms strip_bounds
end OddCycle.Numeric
