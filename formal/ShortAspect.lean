import Directional
import PeakNumbers
import SmallData

/-! # One tangent to the unit circle covers every short polygon -/
open Finset
noncomputable section
namespace OddCycle
variable {n m : ℕ} [NeZero n] {p : Fin n → Plane} (F : Frame p)

/-- Tangent at b=36/85 to √((1+b)/(1-b)), after multiplying by (1-b). -/
theorem unit_tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : x^2 + y^2 = 1) :
    2869 + 4356*y - 7225*y^2 ≤ 3773*x := by
  have hy' : y ≤ 1 := by nlinarith only [hu,hy,sq_nonneg x]
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [hu,mul_nonneg (mul_nonneg (sub_nonneg.mpr hy') (sq_nonneg (85*y-36)))
    (show 0 ≤ 7225*y+4633 by positivity)]

theorem Frame.tangent :
    2869 + 4356*avg F.w (fun i => |F.y i|) - 7225*F.η ≤
      3773*avg F.w (fun i => |F.x i|) := by
  have h : avg F.w (fun i => 2869 + 4356*|F.y i| - 7225*(F.y i)^2) ≤
      avg F.w (fun i => 3773*|F.x i|) := by
    refine sum_le_sum (fun i _ => ?_)
    by_cases hz : F.w i = 0
    · simp [hz]
    have he : |F.x i|^2+|F.y i|^2=1 := by rw [sq_abs,sq_abs,F.unit i hz]
    have ht := unit_tangent (abs_nonneg _) (abs_nonneg _) he
    rw [sq_abs] at ht
    exact mul_le_mul_of_nonneg_left ht (F.axes.pos i)
  rw [avg_sub,avg_add,avg_const F.w F.axes.prob,avg_smul,avg_smul,avg_smul,F.axes.yy] at h
  exact h

theorem Frame.short_depth (hp : BoundaryOrder p) (k H b : ℝ)
    (hη : F.η ≤ H) (hb : 0 ≤ b) (hb' : H ≤ b^2)
    (hk : 4356 ≤ 2*3773*k)
    (h : (2*3773*k-4356)*b ≤ 2869-7225*H) :
    k * span (fun i => F.Y (p i)) ≤ span (fun i => F.X (p i)) / 2 := by
  have hv : avg F.w (fun i => |F.y i|) ≤ b :=
    le_of_sq_le_sq (F.axes.width.2.trans (hη.trans hb')) hb
  have hr : 2*k*avg F.w (fun i => |F.y i|) ≤ avg F.w (fun i => |F.x i|) := by
    linarith only [F.tangent,h,hη,mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hk)]
  have ht := mul_le_mul_of_nonneg_left hr F.pos.le
  rw [mul_left_comm,← F.span_eq hp _ _ F.dy,← F.span_eq hp _ _ F.dx] at ht
  linarith only [ht]

theorem Frame.two_depth (hp : BoundaryOrder p) (hn : n = 2*2+1) (hh : Hard 2 p) :
    (19/25) * span (fun i => F.Y (p i)) ≤ span (fun i => F.X (p i))/2 := by
  have hη := eta_ceiling (H:=0.293) hn (by decide) F.axes.hi (F.determinant hn (by decide) hh)
    (by norm_num)
  exact F.short_depth hp _ _ 0.542 hη.le (by norm_num) (by norm_num) (by norm_num) (by norm_num)

open Support Balanced

omit [NeZero n] in
theorem short_bounds {η : ℝ} (hn : n = 2*m+1) (hm : 3 ≤ m) (hm' : m ≤ 7)
    (hi : η ≤ 1/2) (hd : DetBound m n η) :
    (1/13 ≤ rho m ∧ rho m ≤ 1/2 ∧ rho m + lam (rho m)*η ≤ intercept (rho m)) ∧
    ∃ H b : ℝ, η ≤ H ∧ 0 ≤ b ∧ H ≤ b^2 ∧ 4356 ≤ 2*3773*smallR m ∧
      (2*3773*smallR m-4356)*b ≤ 2869-7225*H := by
  have aux (H b : ℝ)
      (h : 2*(2*(m:ℝ)-1) ≤
       ((2*(m:ℝ)+1)*(4*(m:ℝ)-1)-2*(2*(m:ℝ)-1)) * (H*(1-H)))
      (hr : 1/13 ≤ rho m) (hr' : rho m ≤ 1/2)
      (he : rho m + lam (rho m)*H ≤ intercept (rho m))
      (hb : 0 ≤ b) (hb' : H ≤ b^2) (hk : 4356 ≤ 2*3773*smallR m)
      (hv : (2*3773*smallR m-4356)*b ≤ 2869-7225*H) :
      (1/13 ≤ rho m ∧ rho m ≤ 1/2 ∧ rho m + lam (rho m)*η ≤ intercept (rho m)) ∧
      ∃ H b : ℝ, η ≤ H ∧ 0 ≤ b ∧ H ≤ b^2 ∧ 4356 ≤ 2*3773*smallR m ∧
        (2*3773*smallR m-4356)*b ≤ 2869-7225*H := by
    have hη := (eta_ceiling hn (by omega) hi hd h).le
    have hl : 0 ≤ lam (rho m) := by unfold lam; linarith only [hr]
    exact ⟨⟨hr,hr',(add_le_add le_rfl (mul_le_mul_of_nonneg_left hη hl)).trans he⟩,
      H,b,hη,hb,hb',hk,hv⟩
  rcases (show m=3 ∨ m=4 ∨ m=5 ∨ m=6 ∨ m=7 by omega) with h|h|h|h|h <;> subst m
  · apply aux 0.183 0.428 <;> norm_num [rho,smallR,lam,intercept]
  · apply aux 0.134 0.367 <;> norm_num [rho,smallR,lam,intercept]
  · apply aux 0.106 0.326 <;> norm_num [rho,smallR,lam,intercept]
  · apply aux 0.087 0.295 <;> norm_num [rho,smallR,lam,intercept]
  · apply aux 0.075 0.274 <;> norm_num [rho,smallR,lam,intercept]

#print axioms unit_tangent
#print axioms Frame.two_depth
#print axioms short_bounds
end OddCycle
