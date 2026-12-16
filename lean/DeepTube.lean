import DeepScalar

/-! # Comparison geometry of a strip with a concave depth coordinate -/
open Set Balanced.Single
noncomputable section
namespace Balanced.Deep
variable {E : Type*} [MetricSpace E]

/-- A 1-Lipschitz depth coordinate, concave along the indicated
squared-distance comparison segments. -/
structure Axis (T : E → ℝ) : Prop where
  diff : ∀ p q, |T p-T q| ≤ dist p q
  paths : ∀ x y, ∃ c : ℝ → E, ContinuousOn c (Icc 0 1) ∧ c 0 = x ∧ c 1 = y ∧
    ∀ t ∈ Icc (0:ℝ) 1, dist x (c t) = t*dist x y ∧ dist (c t) y = (1-t)*dist x y ∧
      (1-t)*T x+t*T y ≤ T (c t) ∧
      ∀ p, dist p (c t)^2 ≤ (1-t)*dist p x^2+t*dist p y^2-t*(1-t)*dist x y^2

def Inside (T : E → ℝ) (W : ℝ) (u v p : E) : Prop :=
  0 ≤ T p ∧ dist p u^2 ≤ (T p-T u)^2+W^2 ∧ dist p v^2 ≤ (T p-T v)^2+W^2

structure Tube (T : E → ℝ) (W ρ : ℝ) (u v z : E) : Prop where
  axis : Axis T
  width : 0 ≤ W
  half : 1/2 ≤ ρ
  one : ρ ≤ 1
  left : T u ≤ 0
  right : T v ≤ 0
  sites : dist u v^2 ≤ (T u-T v)^2+W^2
  peak : Inside T W u v z
  depth : W+ρ*Real.sqrt (W^2+(T z)^2) ≤ T z

variable {T : E → ℝ} {W ρ : ℝ} {u v z : E}

theorem Axis.continuous (h : Axis T) : Continuous T := by
  have h₁ : LipschitzWith 1 T := LipschitzWith.of_dist_le_mul fun p q => by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using h.diff p q
  exact h₁.continuous

theorem Axis.comparison (h : Axis T) : Comparison E := by
  intro x y t ht
  obtain ⟨c,_,_,_,hc⟩ := h.paths x y
  obtain ⟨h₁,h₂,_,h₃⟩ := hc t ht
  exact ⟨c t,h₁,h₂,h₃⟩

theorem Inside.flip {x : E} (h : Inside T W u v x) : Inside T W v u x :=
  ⟨h.1,h.2.2,h.2.1⟩

namespace Tube
variable (S : Tube T W ρ u v z)
include S

theorem flip : Tube T W ρ v u z :=
  ⟨S.axis,S.width,S.half,S.one,S.right,S.left,by rw [dist_comm,sub_sq_comm]; exact S.sites,
    S.peak.flip,S.depth⟩

theorem segment {x y : E} (hx : Inside T W u v x) (hy : Inside T W u v y) :
    ∃ c : ℝ → E, ContinuousOn c (Icc 0 1) ∧ c 0 = x ∧ c 1 = y ∧
      ∀ t ∈ Icc (0:ℝ) 1, dist x (c t)+dist (c t) y = dist x y ∧
        (1-t)*T x+t*T y ≤ T (c t) ∧ Inside T W u v (c t) := by
  obtain ⟨c,hc,h₀,h₁,h₂⟩ := S.axis.paths x y
  refine ⟨c,hc,h₀,h₁,?_⟩
  intro t ht
  obtain ⟨h₃,h₄,h₅,h₆⟩ := h₂ t ht
  have ht' := sub_nonneg.mpr ht.2
  have hn := (add_nonneg (mul_nonneg ht' hx.1) (mul_nonneg ht.1 hy.1)).trans h₅
  have ha (p : E) (hp : T p ≤ 0)
      (hxp : dist x p^2 ≤ (T x-T p)^2+W^2) (hyp : dist y p^2 ≤ (T y-T p)^2+W^2) :
      dist (c t) p^2 ≤ (T (c t)-T p)^2+W^2 := by
    have hd := (sq_le_sq₀ (abs_nonneg _) dist_nonneg).mpr (S.axis.diff x y)
    rw [sq_abs] at hd
    have hs := h₆ p
    rw [dist_comm p (c t),dist_comm p x,dist_comm p y] at hs
    exact interpolate _ _ _ _ _ _ _ _ _ (sub_nonneg.mpr (hp.trans hx.1))
      (sub_nonneg.mpr (hp.trans hy.1)) ht.1 ht.2
      (by linarith only [h₅]) (by linarith only [hd]) hxp hyp hs
  exact ⟨by linarith only [h₃,h₄],h₅,hn,ha u S.left hx.2.1 hy.2.1,ha v S.right hx.2.2 hy.2.2⟩

theorem low (x : E) (hx : Inside T W u v x) (hl : 3*(1-ρ)*T x ≤ 2*W) :
    potential ρ u v x ≤ potential ρ u v z := by
  have hr : 0 ≤ ρ := by linarith only [S.half]
  have hU : dist x u ≤ -T u+(W+ρ*T x) := by
    apply shifted_bound _ _ (T x) W _ (neg_nonneg.mpr S.left)
      (add_nonneg S.width (mul_nonneg hr hx.1)) _ (low_estimate W _ _ S.width hx.1 S.half hl)
    rw [neg_add_eq_sub]
    exact hx.2.1
  have hV : dist z v ≤ -T v+Real.sqrt (W^2+(T z)^2) := by
    apply shifted_bound _ _ (T z) W _ (neg_nonneg.mpr S.right)
      (Real.sqrt_nonneg _) _ (Real.sq_sqrt (by positivity)).ge
    rw [neg_add_eq_sub]
    exact S.peak.2.2
  unfold potential
  linarith only [hU,le_of_abs_le (S.axis.diff z u),S.depth,mul_le_mul_of_nonneg_left hV hr,
    mul_le_mul_of_nonneg_left (le_of_abs_le (S.axis.diff x v)) hr]

theorem high (x : E) (hx : Inside T W u v x) (hh : 2*W ≤ 3*(1-ρ)*T x) :
    2*ρ*dist x u*dist x v ≤ dist x u^2 + dist x v^2 - dist u v^2 := by
  have hr := sub_nonneg.mpr S.one
  apply angle_bound (T x-T u) (T x-T v) _ _ _ W _ (sub_nonneg.mpr (S.left.trans hx.1))
    (sub_nonneg.mpr (S.right.trans hx.1)) S.width S.half S.one
    (le_of_abs_le (S.axis.diff x u)) (le_of_abs_le (S.axis.diff x v)) hx.2.1 hx.2.2
  · linarith only [S.sites]
  · linarith only [hh,mul_nonpos_of_nonneg_of_nonpos hr S.left]
  · linarith only [hh,mul_nonpos_of_nonneg_of_nonpos hr S.right]

theorem crossing (x y : E) (hx : Inside T W u v x) (hy : Inside T W u v y)
    (hx' : 2*W ≤ 3*(1-ρ)*T x) (hy' : 3*(1-ρ)*T y ≤ 2*W) :
    ∃ p, dist x p + dist p y = dist x y ∧ Inside T W u v p ∧ 3*(1-ρ)*T p = 2*W := by
  obtain ⟨c,hc,h₀,h₁,h₂⟩ := S.segment hx hy
  let d := fun t => 3*(1-ρ)*T (c t)
  have hd : ContinuousOn d (Icc 0 1) :=
    continuousOn_const.mul (S.axis.continuous.comp_continuousOn hc)
  have he : 2*W ∈ Icc (d 1) (d 0) := by
    dsimp only [d]
    rw [h₁,h₀]
    exact ⟨hy',hx'⟩
  obtain ⟨t,ht,h⟩ := intermediate_value_Icc' zero_le_one hd he
  exact ⟨c t,(h₂ t ht).1,(h₂ t ht).2.2,h⟩

end Tube
#print axioms Tube.segment
#print axioms Tube.low
#print axioms Tube.high
end Balanced.Deep
