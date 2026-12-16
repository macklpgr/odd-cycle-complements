import SpikeEnergy

/-! # A counterexample ray with a direct finite bound on its energy -/
open Set Finset
open scoped RealInnerProductSpace
noncomputable section
namespace Balanced.Single
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def direction (P Q : E) (a b : ℝ) : E := a • P - b • Q

theorem direction_sq (P Q : E) (a b : ℝ) (hp : ‖P‖=1) (hq : ‖Q‖=1) :
    ‖direction P Q a b‖^2 = a^2+b^2-2*a*b*⟪P,Q⟫ := by
  rw [direction,norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right]
  simp only [norm_smul,hp,hq,mul_one,Real.norm_eq_abs,sq_abs]
  ring

theorem ray_angle (P Q : E) (a b s θ : ℝ) (hp : ‖P‖=1) (hq : ‖Q‖=1)
    (hc : 0 ≤ ⟪P,Q⟫) (hab : b ≤ a) (hs : 0 ≤ s)
    (hθ : θ ∈ Icc (0:ℝ) Real.pi) (hcos : Real.cos θ ≤ ⟪P,Q⟫)
    (hu : s • direction P Q a b ≠ -P) (hv : s • direction P Q a b ≠ -Q) :
    InnerProductGeometry.angle (s • direction P Q a b - -P) (s • direction P Q a b - -Q) ≤ θ := by
  let z := s • direction P Q a b
  have h₀ : ⟪P,Q⟫ ≤ 1 := by simpa only [hp,hq,one_mul] using real_inner_le_norm P Q
  have h₁ : ⟪P,Q⟫ ≤ ⟪z+P,z+Q⟫ := by
    have hm : ⟪z+P,z+Q⟫ = ⟪P,Q⟫+s*(a-b)*(1+⟪P,Q⟫)+‖z‖^2 := by
      rw [inner_add_left,inner_add_right,inner_add_right,real_inner_self_eq_norm_sq]
      have hx : ⟪z,Q⟫ = s*(a*⟪P,Q⟫-b) := by
        rw [show z = s • (a • P-b • Q) from rfl,real_inner_smul_left,inner_sub_left,
          real_inner_smul_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hq]
        ring
      have hy : ⟪P,z⟫ = s*(a-b*⟪P,Q⟫) := by
        rw [show z = s • (a • P-b • Q) from rfl,real_inner_smul_right,inner_sub_right,
          real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hp]
        ring
      rw [hx,hy]
      ring
    rw [hm]
    exact (le_add_of_nonneg_right (mul_nonneg (mul_nonneg hs (sub_nonneg.mpr hab))
      (by positivity))).trans (le_add_of_nonneg_right (sq_nonneg _))
  have h₂ : ‖z+P‖*‖z+Q‖ ≤ ⟪z+P,z+Q⟫+1-⟪P,Q⟫ := by
    have hh := norm_sub_sq_real (z+P) (z+Q)
    rw [add_sub_add_left_eq_sub,norm_sub_sq_real P Q,hp,hq] at hh
    linarith only [hh,sq_nonneg (‖z+P‖-‖z+Q‖)]
  have h₃ : ⟪P,Q⟫*(‖z+P‖*‖z+Q‖) ≤ ⟪z+P,z+Q⟫ := by
    linarith only [mul_le_mul_of_nonneg_left h₂ hc,
      mul_nonneg (sub_nonneg.mpr h₀) (sub_nonneg.mpr h₁)]
  apply (Real.strictAntiOn_cos.le_iff_ge hθ
    ⟨InnerProductGeometry.angle_nonneg _ _,InnerProductGeometry.angle_le_pi _ _⟩).mp
  apply hcos.trans
  rw [InnerProductGeometry.cos_angle]
  apply (le_div_iff₀ (mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hu))
    (norm_pos_iff.mpr (sub_ne_zero.mpr hv)))).mpr
  rw [sub_neg_eq_add,sub_neg_eq_add]
  exact h₃

theorem ray_order (P Q : E) (a b s : ℝ) (hp : ‖P‖=1) (hq : ‖Q‖=1)
    (hc : ⟪P,Q⟫ < 1) (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) :
    dist (s • direction P Q a b) (-Q) < dist (s • direction P Q a b) (-P) := by
  have he : dist (s • direction P Q a b) (-P)^2 - dist (s • direction P Q a b) (-Q)^2 =
      2*s*(a+b)*(1-⟪P,Q⟫) := by
    simp only [dist_eq_norm,sub_neg_eq_add,norm_add_sq_real,direction,real_inner_smul_left,
      inner_sub_left,real_inner_self_eq_norm_sq,hp,hq,real_inner_comm Q P]
    ring
  have hh : 0 < 2*s*(a+b)*(1-⟪P,Q⟫) := by have := sub_pos.mpr hc; positivity
  exact (sq_lt_sq₀ dist_nonneg dist_nonneg).mp (sub_pos.mp (he.symm ▸ hh))

private theorem support_low (x p : E) (hp : ‖p‖=1) :
    1+⟪p,x⟫ ≤ dist x (-p) := by
  have h := real_inner_le_norm p (x+p)
  rw [inner_add_right,real_inner_self_eq_norm_sq,hp] at h
  rw [dist_eq_norm,sub_neg_eq_add]
  linarith only [h]

private theorem support_high (x p : E) (hp : ‖p‖=1) :
    dist x (-p) ≤ 1+⟪p,x⟫+‖x‖^2/2 := by
  have h := norm_add_sq_real x p
  rw [hp,real_inner_comm p x] at h
  rw [dist_eq_norm,sub_neg_eq_add]
  linarith only [h,sq_nonneg (‖x+p‖-1)]

theorem ray_loss (P Q : E) (a b k s : ℝ) (hp : ‖P‖=1) (hq : ‖Q‖=1)
    (ha : 0 < a) (hb : 0 < b) (hs : 0 < s)
    (hn : 0 < ‖direction P Q a b‖)
    (hs' : b*s*‖direction P Q a b‖ < 2*(‖direction P Q a b‖-k)) :
    let x := s • direction P Q a b
    k*dist x 0 + a*(dist 0 (-P)-dist x (-P)) - b*(dist 0 (-Q)-dist x (-Q)) < 0 := by
  intro x
  have he : a*⟪P,x⟫-b*⟪Q,x⟫ = s*‖direction P Q a b‖^2 := by
    rw [← real_inner_smul_left,← real_inner_smul_left,← inner_sub_left]
    change ⟪direction P Q a b,s • direction P Q a b⟫ = _
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
  have h₀ : ‖x‖ = s*‖direction P Q a b‖ := by
    rw [show x=s • direction P Q a b from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos hs]
  have h₁ := support_high x Q hq
  rw [h₀] at h₁
  rw [dist_zero_right,h₀,dist_zero_left,dist_zero_left,norm_neg,norm_neg,hp,hq]
  linarith only [he,mul_le_mul_of_nonneg_left (support_low x P hp) ha.le,
    mul_le_mul_of_nonneg_left h₁ hb.le,mul_lt_mul_of_pos_left hs' (mul_pos hs hn)]

#print axioms ray_angle
#print axioms ray_order
#print axioms ray_loss
end Balanced.Single
