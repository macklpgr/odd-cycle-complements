import SupportQuad
import Aspect

/-! # An affine family of directional bounds and its average -/
open Finset
noncomputable section
namespace OddCycle

def tilt (t b : ℝ) := if 0 ≤ t then max 0 b else -max 0 b

namespace Support

theorem affine {r s o t x : ℝ} (hr : 1/13 ≤ r) (hr' : r ≤ 1/2)
    (hs : s = 1 ∨ s = -1) (ho : o = 1 ∨ o = -1)
    (hx : 0 ≤ x) (ht : 0 ≤ t) (hc : t^2+x^2=1) :
    0 ≤ pol (a r s) (d r s o) (q r s o) (lam r) (intercept r) x t := by
  have h₁ := (row (r:=1/13) (.inl rfl) hs ho).circle hx ht hc
  have h₂ := (row (r:=1/2) (.inr rfl) hs ho).circle hx ht hc
  unfold a d q lam intercept pol at *
  linarith only [mul_nonneg (sub_nonneg.mpr hr') h₁,mul_nonneg (sub_nonneg.mpr hr) h₂]

theorem direction {r t b : ℝ} (hr : 1/13 ≤ r) (hr' : r ≤ 1/2)
    (hc : t^2+b^2=1) :
    intercept r ≤ 40/41*|t| - 73/41*|b| - 2*(r+9/41)*tilt t b +
      (1/10 + r/5)*t + (1/4+r)*(t*b) + lam r*b^2 := by
  obtain ⟨s,hs,ts,si⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ t=s*|t| ∧ tilt t b=s*max 0 b := by
    by_cases he : 0 ≤ t
    · exact ⟨1,.inl rfl,by simp [abs_of_nonneg he],by simp [tilt,he]⟩
    · exact ⟨-1,.inr rfl,by simp [abs_of_nonpos (le_of_not_ge he)],by simp [tilt,he]⟩
  obtain ⟨o,ho,bo,oi⟩ : ∃ o : ℝ, (o = 1 ∨ o = -1) ∧ b=o*|b| ∧ 2*max 0 b=(1+o)*|b| := by
    rcases le_total 0 b with h|h
    · exact ⟨1,.inl rfl,by simp [abs_of_nonneg h],
        by rw [max_eq_right h,abs_of_nonneg h]; ring⟩
    · exact ⟨-1,.inr rfl,by simp [abs_of_nonpos h],by rw [max_eq_left h]; ring⟩
  have hu : |t|^2+|b|^2=1 := by simpa only [sq_abs] using hc
  have h := affine hr hr' hs ho (abs_nonneg _) (abs_nonneg _) hu
  unfold pol a d q at h
  rw [sq_abs] at h
  rw [si]
  linarith only [h,congrArg (fun w => s*(r+9/41)*w) oi,congrArg (fun w => (1/10+r/5)*w) ts,
    congrArg (fun w => (1/4+r)*w) (congrArg₂ (· * ·) ts bo)]

theorem mean {I : Type} [Fintype I] {p x y : I → ℝ} {η r : ℝ}
    (h : Axes p x y η) (hunit : ∀ i, p i ≠ 0 → x i^2+y i^2=1)
    (hr : 1/13 ≤ r) (hr' : r ≤ 1/2) (he : r + lam r*η ≤ intercept r) :
    r ≤ 40/41*avg p (fun i => |x i|) - 73/41*avg p (fun i => |y i|) -
        2*(r+9/41)*avg p (fun i => tilt (x i) (y i)) := by
  have hh : avg p (fun _ => intercept r) ≤ avg p (fun i =>
      40/41*|x i| - 73/41*|y i| - 2*(r+9/41)*tilt (x i) (y i) +
      (1/10 + r/5)*x i + (1/4+r)*(x i*y i) + lam r*y i^2) := by
    refine sum_le_sum (fun i _ => ?_)
    by_cases hz : p i = 0
    · simp [hz]
    exact mul_le_mul_of_nonneg_left (direction hr hr' (hunit i hz)) (h.pos i)
  simp only [avg_const p h.prob,avg_add,avg_sub,avg_smul p (40/41),avg_smul p (73/41),
    avg_smul p (2*(r+9/41)),avg_smul p (1/10+r/5),avg_smul p (1/4+r),avg_smul p (lam r),
    h.mx,h.xy,h.yy] at hh
  linarith only [he,hh]
end Support

variable {n : ℕ} [NeZero n] {p : Fin n → Plane} (F : Frame p)

theorem Frame.unit (i : Fin n) (hi : F.w i ≠ 0) : F.x i ^ 2 + F.y i ^ 2 = 1 := by
  have hl : 0 < length p i := by
    rw [← F.mass]; exact mul_pos F.pos (lt_of_le_of_ne (F.axes.pos i) (Ne.symm hi))
  apply mul_left_cancel₀ (pow_ne_zero 2 hl.ne')
  rw [mul_one,mul_add,← mul_pow,← mul_pow,F.dx,F.dy,length,dist_comm,dist_eq_norm,
    F.coords,map_sub,map_sub]

theorem Axes.signs {I : Type} [Fintype I] {w x y : I → ℝ} {η : ℝ}
    (h : Axes w x y η) (a b : ℝ) (ha : a^2=1) (hb : b^2=1) :
    Axes w (fun i => a*x i) (fun i => b*y i) η := by
  refine ⟨h.pos,h.prob,?_,?_,?_,?_,?_,?_,h.lo,h.hi⟩
  · intro i; simpa only [mul_pow,ha,hb,one_mul] using h.unit i
  · rw [avg_smul,h.mx,mul_zero]
  · rw [avg_smul,h.my,mul_zero]
  · simp only [mul_pow,ha,one_mul,h.xx]
  · simp only [mul_pow,hb,one_mul,h.yy]
  · simp_rw [mul_mul_mul_comm a _ b,avg_smul,h.xy,mul_zero]

#print axioms Support.direction
#print axioms Support.mean
#print axioms Frame.unit
end OddCycle
