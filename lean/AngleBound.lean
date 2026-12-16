import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

open Finset Set
open scoped RealInnerProductSpace
noncomputable section
namespace Balanced
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/- The local geometric estimate for the far chain.
   P and Q are the two unit radial vectors at a point of the edge.
   a = i, b = m-i. The change of h is charged in full, so this
   estimate works for every penalty coefficient β in [0,1]. -/

theorem gradient_bound (P Q : E) (hp : ‖P‖ = 1) (hq : ‖Q‖ = 1)
    (haq : Real.sqrt 3 - 1 ≤ Real.cos (InnerProductGeometry.angle P Q))
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a+b) * ‖a • P - b • Q‖ + a*b*(1+‖P-Q‖) ≤ (a+b)^2 := by
  rw [InnerProductGeometry.cos_angle, hp, hq, one_mul, div_one] at haq
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hd : ‖P-Q‖ ≤ Real.sqrt 3 - 1 := by
    have hid := norm_sub_sq_real P Q
    rw [hp,hq] at hid
    have hz : 0 ≤ Real.sqrt 3 - 1 := by nlinarith [Real.sqrt_nonneg (3:ℝ)]
    apply le_of_sq_le_sq _ hz
    linarith only [hs, hid, haq]
  have he := norm_sub_sq_real (a • P) (b • Q)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha,
    abs_of_nonneg hb, hp, hq, real_inner_smul_left, real_inner_smul_right] at he
  have h := mul_le_mul_of_nonneg_left (show 1 + ‖P-Q‖ ≤ 1 + ⟪P,Q⟫ by linarith)
    (mul_nonneg ha hb)
  linarith only [he, h, sq_nonneg ((a+b) - ‖a • P - b • Q‖)]

theorem angle_threshold (θ : ℝ) (hθ : 0 ≤ θ)
    (h : θ ≤ 2 * Real.arcsin ((Real.sqrt 3 - 1)/2)) :
    Real.sqrt 3 - 1 ≤ Real.cos θ := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let r := (Real.sqrt 3 - 1)/2
  have hr : r ∈ Set.Icc (-1:ℝ) 1 := by
    unfold r; constructor <;> nlinarith [Real.sqrt_nonneg (3:ℝ)]
  have ht : 2 * Real.arcsin r ≤ Real.pi := by linarith [Real.arcsin_le_pi_div_two r]
  refine le_trans ?_ (Real.cos_le_cos_of_nonneg_of_le_pi hθ ht h)
  rw [Real.cos_two_mul]
  have he := Real.sin_sq_add_cos_sq (Real.arcsin r)
  rw [Real.sin_arcsin hr.1 hr.2] at he
  unfold r at *
  linarith only [he, hs]

/-- The pointwise far-edge inequality, including the cost of
variation in the difference of distances. -/
theorem far_edge (P Q T : E) (hp : ‖P‖ = 1) (hq : ‖Q‖ = 1) (ht : ‖T‖ = 1)
    (hang : InnerProductGeometry.angle P Q ≤ 2 * Real.arcsin ((Real.sqrt 3 - 1)/2))
    (a b β : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hβ : β ≤ 1) :
    a*b*(1+β*|⟪P,T⟫ - ⟪Q,T⟫|) ≤
      (a+b)^2 + (a+b)*(a*⟪P,T⟫ - b*⟪Q,T⟫) := by
  have g := gradient_bound P Q hp hq
    (angle_threshold _ (InnerProductGeometry.angle_nonneg P Q) hang) a b ha hb
  have h₁ := abs_real_inner_le_norm (P-Q) T
  rw [inner_sub_left, ht, mul_one] at h₁
  have h₂ := abs_real_inner_le_norm (a • P - b • Q) T
  rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, ht, mul_one] at h₂
  have h₃ := mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_left (abs_nonneg _) hβ).trans h₁) (mul_nonneg ha hb)
  have h₄ := mul_le_mul_of_nonneg_left (neg_le_of_abs_le h₂) (add_nonneg ha hb)
  linarith only [g,h₃,h₄]

#print axioms gradient_bound
#print axioms angle_threshold
#print axioms far_edge
end Balanced

namespace Balanced
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Combine the two radial contributions before using Cauchy-Schwarz.
The difficult sign has a factor (2 cos θ - 1) in the squared slack. -/
theorem combined (P Q : E) (hp : ‖P‖ = 1) (hq : ‖Q‖ = 1)
    (hc : 1 / 2 ≤ ⟪P,Q⟫) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ‖(a^2+2*a*b) • P - (b^2+2*a*b) • Q‖ ≤ a^2+a*b+b^2 := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), hp, hq,
    real_inner_smul_left, real_inner_smul_right]
  have hx := mul_le_mul_of_nonneg_left hc
    (show 0 ≤ (a^2+2*a*b)*(b^2+2*a*b) by positivity)
  linarith only [hx]

/-- The same far-edge estimate with the wider 60 degree opening. -/
theorem far_edge_sixty (P Q T : E) (hp : ‖P‖ = 1) (hq : ‖Q‖ = 1) (ht : ‖T‖ = 1)
    (hang : InnerProductGeometry.angle P Q ≤ Real.pi / 3)
    (a b β : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hβ : β ≤ 1) :
    a*b*(1+β*|⟪P,T⟫ - ⟪Q,T⟫|) ≤
      (a+b)^2 + (a+b)*(a*⟪P,T⟫ - b*⟪Q,T⟫) := by
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (InnerProductGeometry.angle_nonneg P Q)
    (show Real.pi / 3 ≤ Real.pi by linarith [Real.pi_pos]) hang
  rw [Real.cos_pi_div_three, InnerProductGeometry.cos_angle, hp, hq, one_mul, div_one] at hc
  have hmon := mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (abs_nonneg (⟪P,T⟫ - ⟪Q,T⟫)) hβ) (mul_nonneg ha hb)
  rcases le_total ⟪Q,T⟫ ⟪P,T⟫ with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hmon ⊢
    have hP := abs_real_inner_le_norm P T
    have hQ := abs_real_inner_le_norm Q T
    rw [hp, ht, one_mul] at hP
    rw [hq, ht, one_mul] at hQ
    linarith only [hmon, mul_nonneg ha hb,
      mul_le_mul_of_nonneg_left (neg_le_of_abs_le hP) (sq_nonneg a),
      mul_le_mul_of_nonneg_left (le_of_abs_le hQ) (sq_nonneg b)]
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hmon ⊢
    have hC := abs_real_inner_le_norm ((a^2+2*a*b) • P - (b^2+2*a*b) • Q) T
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, ht, mul_one] at hC
    linarith only [hmon, neg_le_of_abs_le (hC.trans (combined P Q hp hq hc a b ha hb))]

#print axioms far_edge_sixty
end Balanced
