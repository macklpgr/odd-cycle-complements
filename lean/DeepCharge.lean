import DeepTube

/-! # The truncated potential on a tube -/
open Set Balanced.Single
noncomputable section
namespace Balanced.Deep
variable {E : Type*} [MetricSpace E]
variable {T : E → ℝ} {W ρ : ℝ} {u v z : E}

def truncated (ρ : ℝ) (u v z x : E) := min (potential ρ u v x) (potential ρ u v z)

namespace Tube
variable (S : Tube T W ρ u v z)
include S

theorem test (x y : E) (hx : Inside T W u v x) (hy : Inside T W u v y)
    (hx' : 2*W ≤ 3*(1-ρ)*T x) (hy' : 2*W ≤ 3*(1-ρ)*T y)
    (A B C : ℝ) (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : A^2+B^2-C^2 ≤ 2*A*B*ρ) :
    Test x y u v A B C := by
  have hang (p : E) (hp : Inside T W u v p) (hh : 2*W ≤ 3*(1-ρ)*T p) :
      ang p u v A B C := by
    unfold ang
    linarith only [mul_le_mul_of_nonneg_right hc
      (mul_nonneg (dist_nonneg (x:=p) (y:=u)) (dist_nonneg (x:=p) (y:=v))),
      mul_le_mul_of_nonneg_left (S.high p hp hh) (mul_nonneg ha hb)]
  by_cases h₀ : A*dist x u ≤ B*dist x v
  · exact ⟨x,by simp,Or.inl rfl,Or.inr h₀,hang x hx hx'⟩
  by_cases h₁ : B*dist y v ≤ A*dist y u
  · exact ⟨y,by simp,Or.inr h₁,Or.inl rfl,hang y hy hy'⟩
  obtain ⟨c,hc',hc₀,hc₁,h₂⟩ := S.segment hx hy
  let D := fun t => A*dist (c t) u - B*dist (c t) v
  have hD : ContinuousOn D (Icc 0 1) := by
    exact (continuousOn_const.mul ((continuous_id.dist continuous_const).comp_continuousOn hc')).sub
      (continuousOn_const.mul ((continuous_id.dist continuous_const).comp_continuousOn hc'))
  have hzero : (0:ℝ) ∈ Icc (D 1) (D 0) := by
    dsimp only [D]
    rw [hc₀,hc₁]
    exact ⟨sub_nonpos.mpr (le_of_not_ge h₁),sub_nonneg.mpr (le_of_not_ge h₀)⟩
  obtain ⟨t,ht,h⟩ := intermediate_value_Icc' zero_le_one hD hzero
  obtain ⟨hd,hT,hp⟩ := h₂ t ht
  have he := sub_eq_zero.mp h
  refine ⟨c t,hd,Or.inr he.ge,Or.inr he.le,hang (c t) hp ?_⟩
  linarith only [mul_le_mul_of_nonneg_left hT
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (sub_nonneg.mpr S.one)),
    mul_le_mul_of_nonneg_left hx' (sub_nonneg.mpr ht.2),mul_le_mul_of_nonneg_left hy' ht.1]

theorem high_edge (x y : E) (hx : Inside T W u v x) (hy : Inside T W u v y)
    (hx' : 2*W ≤ 3*(1-ρ)*T x) (hy' : 2*W ≤ 3*(1-ρ)*T y)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (2*ρ-1)*(a*b*dist x y) ≤ edgeGain x y u v a b 1 := by
  apply deep_gain S.axis.comparison x y u v a b ρ ha hb S.half S.one
  exact S.test x y hx hy hx' hy' _ _ _ (by unfold A; positivity)
    (by unfold B; positivity) (angle_cost a b ρ ha hb S.half S.one).2.2.2

theorem charge (x y : E) (hx : Inside T W u v x) (hy : Inside T W u v y)
    (a b β : ℝ) (ha : 0 < a) (hb : 0 < b) (hβ : β ≤ 1) :
    factor a b * (truncated ρ u v z y-truncated ρ u v z x) +
      (2*ρ-1)*(a*b*dist x y) ≤ edgeGain x y u v a b β := by
  have hr : 0 ≤ ρ := by linarith only [S.half]
  have hM : 0 ≤ factor a b := le_min (by positivity) (by positivity)
  have hd : edgeGain x y u v a b 1 ≤ edgeGain x y u v a b β := by
    dsimp only [edgeGain]
    exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hβ ha.le) hb.le) (abs_nonneg _))
  refine le_trans ?_ hd
  unfold truncated
  have hY := min_le_left (potential ρ u v y) (potential ρ u v z)
  by_cases h₀ : potential ρ u v x ≤ potential ρ u v z
  · rw [min_eq_left h₀]
    refine le_trans ?_ (potential_bound x y u v a b ρ ha.le hb.le hr S.one)
    exact add_le_add (mul_le_mul_of_nonneg_left (sub_le_sub hY le_rfl) hM) le_rfl
  rw [min_eq_right (le_of_not_ge h₀)]
  have hx' : 2*W ≤ 3*(1-ρ)*T x := le_of_not_ge (fun h => h₀ (S.low x hx h))
  by_cases hy' : 2*W ≤ 3*(1-ρ)*T y
  · have hl := S.high_edge x y hx hy hx' hy' a b ha hb
    have hm := sub_nonpos.mpr (min_le_right (potential ρ u v y) (potential ρ u v z))
    linarith only [hl,mul_nonpos_of_nonneg_of_nonpos hM hm]
  obtain ⟨p,hp,hp',he⟩ := S.crossing x y hx hy hx' (le_of_not_ge hy')
  have hl := S.high_edge x p hx hp' hx' he.ge a b ha hb
  have hb' := potential_bound p y u v a b ρ ha.le hb.le hr S.one
  have h₁ := mul_le_mul_of_nonneg_left (sub_le_sub hY (S.low p hp' he.le)) hM
  refine le_trans ?_ (gain_cut x y u v p a b ha.le hb.le hp)
  rw [← hp]
  linarith only [hl,hb',h₁]

end Tube
#print axioms Tube.test
#print axioms Tube.charge
end Balanced.Deep
