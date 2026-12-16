import Segment

/-!
# A sharp global comparison of two distances at a base point

Swapping the radial lengths of two unit vectors preserves their distance.
Applying that identity twice proves both the Ptolemy bound and the weighted
distance-difference comparison in an arbitrary real inner product space.
-/
open scoped RealInnerProductSpace
noncomputable section
namespace Balanced
namespace Sites
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem swap_radii (e f : E) (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (s t : ℝ) :
    ‖s • e-t • f‖ = ‖s • f-t • e‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [norm_sub_sq_real,norm_smul,real_inner_smul_left,real_inner_smul_right,
    he,hf,real_inner_comm e f]

theorem radial_form {p a : E} (hp : p ≠ 0) (ha : a ≠ 0) :
    ‖p-a‖ = ‖‖p‖ • unitVec a - ‖a‖ • unitVec p‖ := by
  rw [← swap_radii (unitVec p) (unitVec a) (norm_unitVec hp) (norm_unitVec ha),
    recover_unitVec hp,recover_unitVec ha]

theorem ptolemy_norm (p a v : E) :
    ‖v‖*‖p-a‖ ≤ ‖a‖*‖p-v‖ + ‖p‖*‖a-v‖ := by
  by_cases hp : p = 0
  · subst p
    simp [mul_comm]
  by_cases ha : a = 0
  · subst a
    simp [mul_comm]
  by_cases hv : v = 0
  · subst v
    simp only [norm_zero,zero_mul]
    positivity
  have he :
      ‖v‖ • (‖p‖ • unitVec a - ‖a‖ • unitVec p) =
      ‖a‖ • (‖p‖ • unitVec v - ‖v‖ • unitVec p) +
      ‖p‖ • (‖v‖ • unitVec a - ‖a‖ • unitVec v) := by module
  rw [radial_form hp ha,radial_form hp hv,norm_sub_rev a v,radial_form hv ha]
  have h := (congrArg norm he).le.trans (norm_add_le _ _)
  simpa only [norm_smul,Real.norm_eq_abs,abs_norm] using h

theorem ptolemy (z a v p : E) :
    dist z v * dist p a ≤ dist z a * dist p v + dist p z * dist a v := by
  have h := ptolemy_norm (p-z) (a-z) (v-z)
  simp only [sub_sub_sub_cancel_right] at h
  rw [dist_comm z v,dist_comm z a]
  simp only [dist_eq_norm]
  exact h

theorem swapped_bound (p a v : E) (B : ℝ) (hB : 0 ≤ B)
    (ha : a ≠ 0) (hv : v ≠ 0) :
    ‖p-a‖ ≤ B*‖p-v‖ + ‖p‖*‖unitVec a - B • unitVec v‖ + |‖a‖-B*‖v‖| := by
  by_cases hp : p = 0
  · subst p
    simp only [zero_sub,norm_neg,norm_zero,zero_mul,add_zero]
    linarith only [le_abs_self (‖a‖-B*‖v‖)]
  have he : ‖p‖ • unitVec a - ‖a‖ • unitVec p =
      B • (‖p‖ • unitVec v - ‖v‖ • unitVec p) +
      ‖p‖ • (unitVec a - B • unitVec v) +
      (B*‖v‖-‖a‖) • unitVec p := by module
  rw [radial_form hp ha,radial_form hp hv,he]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add_right (norm_add_le _ _) _).trans ?_
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hB,abs_norm,norm_unitVec hp,
    abs_sub_comm (B*‖v‖) ‖a‖,mul_one,le_refl]

/-- The local slope bound follows from the global comparison using only
supporting inequalities for the norm, without a differentiability hypothesis. -/
theorem support_lower (p a : E) (ha : a ≠ 0) :
    ‖a‖-⟪unitVec a,p⟫ ≤ ‖p-a‖ := by
  have h := real_inner_le_norm (unitVec a) (a-p)
  have he : ⟪unitVec a,a⟫ = ‖a‖ := by
    rw [unitVec,real_inner_smul_left,real_inner_self_eq_norm_sq]
    have h₀ := (norm_pos_iff.mpr ha).ne'
    field_simp
  rw [inner_sub_right,he,norm_unitVec ha,one_mul,norm_sub_rev a p] at h
  exact h

theorem support_upper (p v : E) (hv : v ≠ 0) :
    2*‖v‖*(‖p-v‖-‖v‖+⟪unitVec v,p⟫) ≤ ‖p‖^2 := by
  have h : ‖v‖*⟪unitVec v,p⟫ = ⟪p,v⟫ := by
    rw [← real_inner_smul_left,recover_unitVec hv,real_inner_comm]
  linarith only [h,norm_sub_sq_real p v,sq_nonneg (‖p-v‖-‖v‖)]

theorem norm_of_quadratic_bound (D : E) (b c d : ℝ)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 < d)
    (h : ∀ p : E, d*(⟪D,p⟫-c*‖p‖) ≤ b*‖p‖^2) :
    ‖D‖ ≤ c := by
  by_contra! hD
  have hpos := hc.trans_lt hD
  let t := d*(‖D‖-c)/((b+1)*‖D‖)
  have ht : 0 < t := div_pos (mul_pos hd (sub_pos.mpr hD)) (by positivity)
  have he : t*((b+1)*‖D‖) = d*(‖D‖-c) := div_mul_cancel₀ _ (by positivity)
  have hp := h (t • D)
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg ht.le] at hp
  have h₂ := congrArg (fun x : ℝ => t*‖D‖*x) he
  dsimp only at h₂
  linarith only [hp,h₂,sq_pos_of_pos (mul_pos ht hpos)]

theorem necessary_slope (a v : E) (B C : ℝ) (ha : a ≠ 0) (hv : v ≠ 0)
    (hB : 0 ≤ B) (hC : 0 ≤ C)
    (h : ∀ p : E, ‖p-a‖-B*‖p-v‖ ≤ ‖a‖-B*‖v‖ + C*‖p‖) :
    ‖unitVec a - B • unitVec v‖ ≤ C := by
  rw [norm_sub_rev]
  apply norm_of_quadratic_bound _ B C (2*‖v‖) hB hC
    (mul_pos (by norm_num) (norm_pos_iff.mpr hv))
  intro p
  rw [inner_sub_left,real_inner_smul_left]
  have hh := (sub_le_sub (support_lower p a ha) le_rfl).trans (h p)
  linarith only [mul_le_mul_of_nonneg_left hh (norm_nonneg v),
    mul_le_mul_of_nonneg_left (support_upper p v hv) hB]

end Sites

/-- Global comparison with the signed distance difference at z. -/
def twoSite {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (z a v : E) (B C : ℝ) : Prop :=
  ∀ p : E, dist p a - B*dist p v ≤ dist z a - B*dist z v + C*dist p z

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pointwise sufficiency. -/
theorem three_distance (z a v p : E) (B C : ℝ) (ha : a ≠ z) (hv : v ≠ z)
    (hB : 0 ≤ B) (hcap : (B-C)*dist z v ≤ dist z a-dist a v)
    (hangle : ‖unitVec (a-z) - B • unitVec (v-z)‖ ≤ C) :
    dist p a - B*dist p v ≤ dist z a - B*dist z v + C*dist p z := by
  rcases le_total (dist z a) (B*dist z v) with h|h
  · have h₁ : dist z v-dist p z ≤ dist p v := by
      linarith only [dist_triangle_left z v p]
    apply le_of_mul_le_mul_left _ (dist_pos.mpr (Ne.symm hv))
    linarith only [Sites.ptolemy z a v p,
      mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr h),
      mul_le_mul_of_nonneg_right hcap (dist_nonneg (x := p) (y := z))]
  · have hs := Sites.swapped_bound (p-z) (a-z) (v-z) B hB (sub_ne_zero.mpr ha)
      (sub_ne_zero.mpr hv)
    simp only [sub_sub_sub_cancel_right, ← dist_eq_norm] at hs
    rw [dist_comm a z, dist_comm v z, abs_of_nonneg (sub_nonneg.mpr h)] at hs
    rw [← dist_eq_norm] at hangle
    linarith only [hs,mul_le_mul_of_nonneg_left hangle (dist_nonneg (x := p) (y := z))]

/-- Sharp criterion. The endpoint and radial-gradient tests together are both
necessary and sufficient, in every dimension. -/
theorem twoSite_iff (z a v : E) (B C : ℝ) (ha : a ≠ z) (hv : v ≠ z)
    (hB : 0 ≤ B) (hC : 0 ≤ C) :
    twoSite z a v B C ↔
      (B-C)*dist z v ≤ dist z a-dist a v ∧
      ‖unitVec (a-z) - B • unitVec (v-z)‖ ≤ C := by
  constructor
  · intro h
    constructor
    · have ht := h v
      rw [dist_self,dist_comm v a,dist_comm v z] at ht
      linarith only [ht]
    · apply Sites.necessary_slope _ _ _ _ (sub_ne_zero.mpr ha) (sub_ne_zero.mpr hv) hB hC
      intro p
      have ht := h (p+z)
      rw [dist_comm z a,dist_comm z v] at ht
      simp only [dist_eq_norm,add_sub_cancel_right] at ht
      rw [show p-(a-z) = p+z-a by abel, show p-(v-z) = p+z-v by abel]
      exact ht
  · exact fun h p => three_distance z a v p B C ha hv hB h.1 h.2

#print axioms Sites.ptolemy
#print axioms Sites.swapped_bound
#print axioms three_distance
#print axioms twoSite_iff
end Balanced
