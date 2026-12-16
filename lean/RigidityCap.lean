import Collapse

/-!
# Quantitative loss when a collapsed cap has more than one jump

The estimate follows from a squared-distance comparison on each chord.
The first chord is free. Its successors cost at least one eighth of their length.
-/
open Finset
noncomputable section

namespace Balanced.Rigid

private theorem slack (m w d e : ℝ) (hm : 0 < m) (hw : 0 ≤ w) (hd : 0 ≤ d)
    (he : e^2 ≤ (m^2-2*w)*d^2) (h : w*d+m*e ≤ m^2*d) :
    w^2/(2*m^2)*d + (w*d+m*e) ≤ m^2*d := by
  rw [← le_sub_iff_add_le, div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 2*m^2)]
  rcases hd.eq_or_lt with rfl|hd
  · simpa only [mul_zero] using
      mul_nonneg (sub_nonneg.mpr h) (show (0:ℝ) ≤ 2*m^2 by positivity)
  apply le_of_mul_le_mul_right _ hd
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg m),
    sq_nonneg (m^2*d-(w*d+m*e)), mul_nonneg (mul_nonneg hw hd.le) (sub_nonneg.mpr h)]

theorem cap_arithmetic_loss (a b d p q : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hp : p ≤ d) (hq : q ≤ d) (h : 0 < p → 0 < q → p^2 + q^2 ≤ d^2) :
    (a*b)^2/(2*(a+b)^2)*d + (a*b*d + (a+b)*(a*p+b*q)) ≤ (a+b)^2*d := by
  have hp' : max p 0 ≤ d := max_le hp hd
  have hq' : max q 0 ≤ d := max_le hq hd
  have h' : (max p 0)^2 + (max q 0)^2 ≤ d^2 := by
    rcases le_or_gt p 0 with h₁|h₁
    · rw [max_eq_right h₁, zero_pow (by decide : 2 ≠ 0), zero_add]
      exact (sq_le_sq₀ (le_max_right _ _) hd).mpr hq'
    rcases le_or_gt q 0 with h₂|h₂
    · rw [max_eq_right h₂, zero_pow (by decide : 2 ≠ 0), add_zero]
      exact (sq_le_sq₀ (le_max_right _ _) hd).mpr hp'
    rw [max_eq_left h₁.le, max_eq_left h₂.le]
    exact h h₁ h₂
  have hh : (a*max p 0+b*max q 0)^2 ≤ ((a+b)^2-2*(a*b))*d^2 := by
    linarith only [sq_nonneg (a*max q 0-b*max p 0),
      mul_le_mul_of_nonneg_left h' (add_nonneg (sq_nonneg a) (sq_nonneg b))]
  have hm := add_pos_of_pos_of_nonneg ha hb
  have hs := cap_arithmetic a b d _ _ ha.le hb hd hp' hq' (fun _ _ => h')
  refine le_trans ?_ (slack _ _ _ _ hm (mul_nonneg ha.le hb) hd hh hs)
  exact add_le_add le_rfl (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha.le)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)) hm.le))

def capWeight (m i : ℕ) : ℝ := (((m:ℝ)-i)*i)^2 / (2*(m:ℝ)^2)

theorem capWeight_bound {m i : ℕ} (hi : 0 < i) (him : i < m) :
    1/8 ≤ capWeight m i := by
  have h₁ : (1:ℝ) ≤ i := by exact_mod_cast hi
  have h₂ : (i:ℝ)+1 ≤ m := by exact_mod_cast him
  have h₃ : 0 < (m:ℝ) := by linarith
  have h₄ : (m:ℝ) ≤ 2*(((m:ℝ)-i)*i) := by
    linarith only [mul_le_mul_of_nonneg_left h₁ (show (0:ℝ) ≤ (m:ℝ)-i by linarith),
      mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ (m:ℝ)-i by linarith) (Nat.cast_nonneg i)]
  unfold capWeight
  rw [le_div_iff₀ (by positivity : (0:ℝ) < 2*(m:ℝ)^2)]
  linarith only [pow_le_pow_left₀ h₃.le h₄ 2]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem cap_loss (m : ℕ) (q : ℕ → E) (x : E) (hu : dist x (q 0) ≤ dist x (q m)) :
    ∑ i ∈ range m, capWeight m i * edge q i ≤ collapsed m q x (q 0) := by
  rw [dist_comm x (q 0), dist_comm x (q m)] at hu
  let A := toPoint q (q 0)
  let B := fun i => clipped x (dist (q m) x) (q i)
  have hs : (∑ i ∈ range m, (capWeight m i * edge q i +
      ((i:ℝ) * ((m:ℝ)-i) * edge q i +
      (m:ℝ) * (((m:ℝ)-i) * change A i - (i:ℝ) * change B i)))) ≤
      ∑ i ∈ range m, (m:ℝ)^2 * edge q i := by
    apply sum_le_sum
    intro i hi
    have him : (i:ℝ) < m := Nat.cast_lt.mpr (mem_range.mp hi)
    have hp := le_of_abs_le (abs_dist_sub_le (q (i+1)) (q i) (q 0))
    rw [dist_comm (q (i+1)) (q i)] at hp
    have h := cap_arithmetic_loss ((m:ℝ)-i) i _ _ _ (sub_pos.mpr him)
      (Nat.cast_nonneg i) dist_nonneg hp (clipped_sub_le x (dist (q m) x) _ _)
      (fun h₁ h₂ => clipped_pythagoras _ _ _ _ _ hu (sub_pos.mp h₁) (sub_nonneg.mp h₂.le))
    rw [sub_add_cancel] at h
    dsimp [A, B, toPoint, change, edge, capWeight]
    linarith only [h]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_sub_distrib,
    left_sum, right_sum, ← mul_sum] at hs
  have h₀ : A 0 = 0 := dist_self _
  have hm : B m = dist (q m) x := max_self _
  have ht : (∑ i ∈ range m, A (i+1)) = radial m (tailPath q) (q 0) := rfl
  have hp : radial m (tailPath q) x ≤ ∑ i ∈ range m, B (i+1) :=
    sum_le_sum fun i _ => le_max_right _ _
  rw [h₀,hm,ht] at hs
  rw [collapsed_start, along]
  linarith only [hs, pairs_tail_le_edges m q, mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg m)]

theorem cap_zero_start (m : ℕ) (q : ℕ → E) (x : E) (hu : dist x (q 0) ≤ dist x (q m))
    (h : collapsed m q x (q 0) ≤ 0) : ∀ i, 0 < i → i ≤ m → q i = q m := by
  have he : ∀ i, 0 < i → i < m → q i = q (i+1) := by
    intro i hi him
    have hz := single_le_sum (s := range m) (f := fun j => capWeight m j * edge q j)
      (fun j _ => mul_nonneg (by unfold capWeight; positivity) dist_nonneg) (mem_range.mpr him)
    have hpos := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/8) (capWeight_bound hi him)
    apply dist_eq_zero.mp
    apply le_antisymm _ dist_nonneg
    apply le_of_mul_le_mul_left _ hpos
    rw [mul_zero]
    exact hz.trans ((cap_loss m q x hu).trans h)
  intro i hi him
  induction him using Nat.decreasingInduction with
  | self => rfl
  | of_succ i hlt ih => exact (he i hi hlt).trans (ih (by omega))

theorem cap_zero_end (m : ℕ) (q : ℕ → E) (x : E) (hv : dist x (q m) ≤ dist x (q 0))
    (h : collapsed m q x (q m) ≤ 0) : ∀ i, i < m → q i = q 0 := by
  intro i hi
  have hs := cap_zero_start m (flipPath m q) x
  rw [show flipPath m q 0 = q m by simp [flipPath],
    show flipPath m q m = q 0 by simp [flipPath], collapsed_flip] at hs
  have he := hs hv h (m-i) (by omega) (by omega)
  simpa only [flipPath, Nat.sub_sub_self hi.le] using he

#print axioms cap_loss
#print axioms cap_zero_start
#print axioms cap_zero_end
end Balanced.Rigid
