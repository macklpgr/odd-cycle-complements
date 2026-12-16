import Segment
import Lower

/-!
# Far-edge estimates as finite differences

For each sign we apply the one-variable mean value theorem to a signed linear
combination of the distances. We only select the sign after taking differences.
-/
open Set Finset
open scoped RealInnerProductSpace
noncomputable section
namespace Balanced

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Any uniform signed projection bound controls the corresponding finite
distance differences. This version makes no hypothesis on the coefficients. -/
theorem projected_difference (x y u v : E) (k a b : ℝ)
    (hs : ∀ t ∈ Ioo (0:ℝ) 1, onEdge x y t ≠ u → onEdge x y t ≠ v →
      0 ≤ k + a * ⟪unitVec (onEdge x y t-u), unitVec (y-x)⟫
            - b * ⟪unitVec (onEdge x y t-v), unitVec (y-x)⟫) :
    0 ≤ k * dist x y + a*(dist y u-dist x u) - b*(dist y v-dist x v) := by
  by_cases hxy : y = x
  · subst y
    simp
  have hn := sub_ne_zero.mpr hxy
  let p := onEdge x y
  let g := fun t => k*‖y-x‖*t + a*dist (p t) u - b*dist (p t) v
  have hc : Continuous g :=
    ((continuous_const.mul continuous_id).add
      (continuous_const.mul ((onEdge_continuous x y).dist continuous_const))).sub
      (continuous_const.mul ((onEdge_continuous x y).dist continuous_const))
  have hd : ∀ t ∈ Ioo (0:ℝ) 1, p t ≠ u → p t ≠ v →
      ∃ d : ℝ, HasDerivAt g d t ∧ 0 ≤ d := by
    intro t ht hu hv
    have d₀ := (hasDerivAt_id' t).const_mul (k*‖y-x‖)
    have du := (onEdge_distance_deriv x y u t hu).const_mul a
    have dv := (onEdge_distance_deriv x y v t hv).const_mul b
    refine ⟨_, (d₀.fun_add du).fun_sub dv, ?_⟩
    have hproj : ∀ w : E, ⟪w,y-x⟫ = ‖y-x‖*⟪w, unitVec (y-x)⟫ := by
      intro w
      rw [← real_inner_smul_right, recover_unitVec hn]
    rw [hproj, hproj (unitVec (onEdge x y t-v))]
    linarith only [mul_nonneg (norm_nonneg (y-x)) (hs t ht hu hv)]
  have h := monotone_segment p (onEdge_injective hn) u v g hc hd
  have h₀ : p 0 = x := by simp [p, onEdge]
  have h₁ : p 1 = y := by simp [p, onEdge]
  unfold g at h
  rw [h₀,h₁] at h
  rw [dist_comm x y, dist_eq_norm y x]
  linarith only [h]

/-- A signed linear form on the two radial increments. -/
theorem far_signed (x y u v : E) (a b σ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hσ : |σ| ≤ 1) (hang : seesSixty x y u v) :
    0 ≤ ((a+b)^2-a*b)*dist x y +
      ((a+b)*a-σ*a*b)*(dist y u-dist x u) - ((a+b)*b-σ*a*b)*(dist y v-dist x v) := by
  by_cases hxy : y = x
  · subst y
    simp
  apply projected_difference
  intro t ht hu hv
  let P := unitVec (onEdge x y t-u)
  let Q := unitVec (onEdge x y t-v)
  let T := unitVec (y-x)
  have hp := sub_ne_zero.mpr hu
  have hq := sub_ne_zero.mpr hv
  have hθ : InnerProductGeometry.angle P Q ≤ Real.pi / 3 := by
    rw [unitVec_angle hp hq]
    exact hang t ht hu hv
  have h := far_edge_sixty P Q T (norm_unitVec hp) (norm_unitVec hq)
    (norm_unitVec (sub_ne_zero.mpr hxy)) hθ a b 1 ha hb le_rfl
  have hs : σ*(⟪P,T⟫-⟪Q,T⟫) ≤ |⟪P,T⟫-⟪Q,T⟫| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hσ
  change 0 ≤ _ + _ * ⟪P,T⟫ - _ * ⟪Q,T⟫
  linarith only [h, mul_le_mul_of_nonneg_left hs (mul_nonneg ha hb)]

theorem edgeGain_nonneg (x y u v : E) (a b β : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hβ : β ≤ 1) (hang : seesSixty x y u v) :
    0 ≤ edgeGain x y u v a b β := by
  dsimp only [edgeGain]
  have hmono := mul_le_of_le_one_left
    (mul_nonneg (mul_nonneg ha hb) (abs_nonneg ((dist y u-dist x u)-(dist y v-dist x v)))) hβ
  rcases le_total 0 ((dist y u-dist x u)-(dist y v-dist x v)) with h|h
  · rw [abs_of_nonneg h] at hmono ⊢
    linarith only [hmono, far_signed x y u v a b 1 ha hb (by norm_num) hang]
  · rw [abs_of_nonpos h] at hmono ⊢
    linarith only [hmono, far_signed x y u v a b (-1) ha hb (by norm_num) hang]

theorem lowerSum_nonneg (m : ℕ) (hm : 0 < m) (f : ℕ → E) (u v : E)
    (hang : farSixty m f u v) : 0 ≤ lowerSum m f u v := by
  apply sum_nonneg
  intro i hi
  have hi' := mem_range.mp hi
  have hb : (i:ℝ)+1 ≤ m := by exact_mod_cast (show i+1 ≤ m by omega)
  exact edgeGain_nonneg _ _ _ _ _ _ _ (by positivity) (sub_nonneg.mpr hb)
    (beta_le_one m hm) (hang i hi)

#print axioms projected_difference
#print axioms far_signed
#print axioms edgeGain_nonneg
#print axioms lowerSum_nonneg
end Balanced
