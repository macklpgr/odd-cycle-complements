import RigidityExample
import Stability

/-!
# A triangle with prescribed optimal masses

Use positive numbers u,v,w satisfying the strict triangle inequalities.
We express the distances as functions of these numbers and give a
sum-of-squares certificate of optimality for all real class weights.
-/

noncomputable section
namespace OddCycle.Stability
open OddCycle.Tomar OddCycle.Tomar.Rigid

def side (u v w : ℝ) : ℝ := ((u+v)^2-w^2)/(4*u*v)

structure Weights (u v w : ℝ) : Prop where
  hu : 0 < u
  hv : 0 < v
  hw : 0 < w
  uv : w < u+v
  uw : v < u+w
  vw : u < v+w

variable {u v w : ℝ}

theorem Weights.swap (h : Weights u v w) : Weights v u w :=
  ⟨h.hv,h.hu,h.hw,by linarith only [h.uv],h.vw,h.uw⟩

theorem Weights.rev (h : Weights u v w) : Weights w v u :=
  ⟨h.hw,h.hv,h.hu,by linarith only [h.vw],by linarith only [h.uw],by linarith only [h.uv]⟩

theorem side_swap (u v w : ℝ) : side v u w = side u v w := by
  unfold side
  rw [add_comm v u, mul_right_comm 4 v u]

theorem Weights.range (h : Weights u v w) : 0 < side u v w ∧ side u v w < 1 := by
  have hu := h.hu
  have hv := h.hv
  have hw := h.hw
  unfold side
  rw [lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  constructor
  · nlinarith only [mul_pos (sub_pos.mpr h.uv) (show 0 < u+v+w by positivity)]
  · nlinarith only [mul_pos (sub_pos.mpr h.uw) (sub_pos.mpr h.vw)]

theorem Weights.tri (h : Weights u v w) :
    side v w u < side u v w + side u w v := by
  have hu := h.hu
  have hv := h.hv
  have hw := h.hw
  have id : side u v w + side u w v - side v w u =
      (u+v+w)*(u+v-w)*(u+w-v)/(4*u*v*w) := by
    unfold side
    field_simp
    ring
  apply sub_pos.mp
  rw [id]
  exact div_pos (mul_pos (mul_pos (by positivity) (sub_pos.mpr h.uv)) (sub_pos.mpr h.uw))
    (by positivity)

theorem Weights.metric (h : Weights u v w) :
    side u v w < side u w v + side v w u ∧
    side u w v < side u v w + side v w u ∧
    side v w u < side u v w + side u w v := by
  refine ⟨?_,?_,h.tri⟩
  · have p := h.rev.tri
    rw [side_swap u v w, side_swap v w u, side_swap u w v,add_comm] at p
    exact p
  · have p := h.swap.tri
    rw [side_swap u v w] at p
    exact p

/-- The reduced quadratic gap is positive semidefinite, with null ray
given by the prescribed weights. -/
theorem Weights.squares (h : Weights u v w) (X Y Z : ℝ) :
    w^2*((X+Y+Z)^2 - quad (side u v w) (side u w v) (side v w u) X Y Z) =
      (1-side u v w)*(w*(X+Y)-(u+v)*Z)^2 +
      side u v w*(w*(X-Y)-(u-v)*Z)^2 := by
  have hu := h.hu
  have hv := h.hv
  have hw := h.hw
  unfold side quad
  field_simp
  ring

theorem Weights.upper (h : Weights u v w) (X Y Z : ℝ) (hs : X+Y+Z=1) :
    quad (side u v w) (side u w v) (side v w u) X Y Z ≤ 1 := by
  have hw := h.hw
  have hsq := h.squares X Y Z
  rw [hs,one_pow] at hsq
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (show 0 < w^2 by positivity)
  rw [hsq]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr h.range.2.le) (sq_nonneg _))
    (mul_nonneg h.range.1.le (sq_nonneg _))

theorem Weights.lower (h : Weights u v w) :
    quad (side u v w) (side u w v) (side v w u)
      (u/(u+v+w)) (v/(u+v+w)) (w/(u+v+w)) = 1 := by
  have hu := h.hu
  have hv := h.hv
  have hw := h.hw
  unfold side quad
  field_simp
  ring

end OddCycle.Stability

