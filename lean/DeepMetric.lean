import SingleGain
import Peak

/-!
# A signed estimate retaining a prescribed fraction of the weighted length

The coefficient min(2ma,m²/2) is increasing and then constant.
Taking the loss parameter β all the way to 1 covers both imbalance signs.
-/
open Balanced.Single
noncomputable section
namespace Balanced.Deep

def factor (a b : ℝ) := min (2*(a+b)*a) ((a+b)^2/2)

private theorem square_bounds (P Q C U V L : ℝ)
    (hu : |U| ≤ L) (hv : |V| ≤ L)
    (h₁ : P+Q ≤ C) (h₂ : -(P+Q) ≤ C) (h₃ : P-Q ≤ C) (h₄ : Q-P ≤ C) :
    P*U + Q*V ≤ C*L := by
  have hc : |P|+|Q| ≤ C := by
    rcases le_total 0 P with hp|hp <;> rcases le_total 0 Q with hq|hq <;>
      simp only [abs_of_nonneg, abs_of_nonpos, hp, hq] <;> linarith only [h₁,h₂,h₃,h₄]
  have hl := (abs_nonneg U).trans hu
  calc
    _ ≤ |P*U| + |Q*V| := add_le_add (le_abs_self _) (le_abs_self _)
    _ ≤ (|P|+|Q|)*L := by
      rw [abs_mul,abs_mul,add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hu (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hv (abs_nonneg _))
    _ ≤ _ := mul_le_mul_of_nonneg_right hc hl

theorem arithmetic (a b ρ U V L : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr : 0 ≤ ρ) (hr' : ρ ≤ 1) (hu : |U| ≤ L) (hv : |V| ≤ L) :
    factor a b*(U-ρ*V) + (2*ρ-1)*(a*b*L) ≤
      ((a+b)^2-a*b)*L + (a+b)*(a*U-b*V) - a*b*|U-V| := by
  let M := factor a b
  let C := (a+b)^2-2*ρ*a*b
  have hw := mul_nonneg ha hb
  have h₁ : 2*a*b ≤ M := le_min
    (by linarith only [sq_nonneg a]) (by linarith only [sq_nonneg (a-b)])
  have h₂ : M ≤ 2*(a+b)*a := min_le_left _ _
  have h₃ : M ≤ (a+b)^2/2 := min_le_right _ _
  have h₄ : (1-ρ)*M-(a+b)*(a-b) ≤ C := by
    unfold C
    linarith only [mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hr'), mul_nonneg hr (sq_nonneg a)]
  have h₅ : (a+b)*(a-b)-(1-ρ)*M ≤ C := by
    unfold C
    have hM := (show 0 ≤ 2*a*b by positivity).trans h₁
    linarith only [sq_nonneg b,mul_nonneg (sub_nonneg.mpr hr') hM,
      mul_nonneg (sub_nonneg.mpr hr') hw]
  have h₆ : (1+ρ)*M-(a+b)^2+2*a*b ≤ C := by
    unfold C
    have hm := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 1+ρ by positivity)
    linarith only [hm,mul_nonneg (show 0 ≤ 1+ρ by positivity) (sq_nonneg (a-b)),
      mul_nonneg (sub_nonneg.mpr hr') (sq_nonneg (a+b))]
  have h₇ : (a+b)^2+2*a*b-(1+ρ)*M ≤ C := by
    unfold C
    linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1+ρ by positivity)]
  change M*(U-ρ*V) + _ ≤ _
  rcases le_total U V with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    have h₈ := square_bounds (M-(a+b)*a-a*b) ((a+b)*b+a*b-ρ*M) C U V L hu hv
      (by linarith only [h₄]) (by linarith only [h₅])
      (by linarith only [h₆,hw]) (by linarith only [h₇])
    unfold C at h₈
    linarith only [h₈]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    have h₈ := square_bounds (M-(a+b)*a+a*b) ((a+b)*b-a*b-ρ*M) C U V L hu hv
      (by linarith only [h₄]) (by linarith only [h₅])
      (by linarith only [h₆]) (by linarith only [h₇,hw])
    unfold C at h₈
    linarith only [h₈]

variable {E : Type*} [MetricSpace E]

theorem potential_bound (x y u v : E) (a b ρ : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ ρ) (hr' : ρ ≤ 1) :
    factor a b * (potential ρ u v y - potential ρ u v x) +
      (2*ρ-1)*(a*b*dist x y) ≤ edgeGain x y u v a b 1 := by
  have hu := abs_dist_sub_le y x u
  have hv := abs_dist_sub_le y x v
  rw [dist_comm y x] at hu hv
  dsimp only [potential, edgeGain]
  linarith only [arithmetic a b ρ _ _ _ ha hb hr hr' hu hv]

def cost (a b ρ : ℝ) : ℝ := (a+b)^2 - 2*ρ*a*b

theorem angle_cost (a b ρ : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hr : 1/2 ≤ ρ) (hr' : ρ ≤ 1) :
    0 ≤ cost a b ρ ∧ A a b 1 ≤ B a b 1 + cost a b ρ ∧
    B a b 1 ≤ A a b 1 + cost a b ρ ∧
    A a b 1 ^ 2 + B a b 1 ^ 2 - cost a b ρ ^ 2 ≤ 2*A a b 1*B a b 1*ρ := by
  have hw := mul_nonneg (sub_nonneg.mpr hr') (mul_pos ha hb).le
  unfold cost A B
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [hw, sq_nonneg a,sq_nonneg b]
  · linarith only [hw, sq_nonneg b]
  · linarith only [hw, sq_nonneg a]
  · linarith only [mul_nonneg (mul_nonneg (show 0 ≤ 2*ρ-1 by linarith)
      (show 0 ≤ 1+ρ by linarith)) (sq_nonneg (a*b))]

theorem deep_gain (hc : Comparison E) (x y u v : E) (a b ρ : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hr : 1/2 ≤ ρ) (hr' : ρ ≤ 1)
    (ht : Test x y u v (A a b 1) (B a b 1) (cost a b ρ)) :
    (2*ρ-1)*(a*b*dist x y) ≤ edgeGain x y u v a b 1 := by
  dsimp only [edgeGain]
  rcases le_total (dist y u-dist x u) (dist y v-dist x v) with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    obtain ⟨hc',h₁,h₂,_⟩ := angle_cost a b ρ ha hb hr hr'
    have hs := ht.signed hc (by unfold A; positivity) (by unfold B; positivity) hc' h₁ h₂
    unfold cost A B at hs
    linarith only [hs]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    have hu := dist_triangle x y u
    have hv := dist_triangle_left y v x
    linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg a),
      mul_le_mul_of_nonneg_left hv (sq_nonneg b),
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hr') (mul_pos ha hb).le)
        (dist_nonneg (x:=x) (y:=y))]

theorem gain_cut (x y u v z : E) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hz : dist x z + dist z y = dist x y) :
    edgeGain x z u v a b 1 + edgeGain z y u v a b 1 ≤ edgeGain x y u v a b 1 := by
  have h : (dist y u-dist x u)-(dist y v-dist x v) =
      ((dist z u-dist x u)-(dist z v-dist x v)) + ((dist y u-dist z u)-(dist y v-dist z v)) :=
    by ring
  dsimp only [edgeGain]
  rw [← hz,h]
  linarith only [mul_le_mul_of_nonneg_left (abs_add_le
    ((dist z u-dist x u)-(dist z v-dist x v)) ((dist y u-dist z u)-(dist y v-dist z v)))
    (mul_nonneg ha hb)]

#print axioms arithmetic
#print axioms potential_bound
#print axioms deep_gain
end Balanced.Deep
