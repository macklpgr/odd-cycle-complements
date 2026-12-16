import SingleGain

/-! # The worst radial coefficient occurs at either outermost edge -/
noncomputable section
namespace Balanced.Single

def threshold (m : ℕ) : ℝ :=
  1 - (2*(m:ℝ)^2+((m:ℝ)-1)) /
    (2*((1+beta m)*(m:ℝ)^2+(beta m)^2*((m:ℝ)-1)))

private def den (M β w : ℝ) : ℝ := (1+β)*M^2 + β^2*w

private theorem den_pos (m : ℕ) (hm : 2 ≤ m) :
    0 < den m (beta m) ((m:ℝ)-1) := by
  have h : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  have hp : 0 < (m:ℝ) := by linarith only [h]
  have hw : 0 < (m:ℝ)-1 := by linarith only [h]
  have hb := beta_nonneg m (by omega)
  unfold den
  positivity

theorem threshold_bounds (m : ℕ) (hm : 2 ≤ m) : 0 < threshold m ∧ threshold m < 1/2 := by
  have h : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  have hp : 0 < (m:ℝ) := by linarith only [h]
  have hw : 0 < (m:ℝ)-1 := by linarith only [h]
  have hb := beta_half m hm
  have hb' : beta m < 1 := (div_lt_one hp).2 (by linarith)
  have hd := mul_pos (by norm_num : (0:ℝ)<2) (den_pos m hm)
  unfold den at hd
  unfold threshold
  constructor
  · rw [sub_pos,div_lt_iff₀ hd]
    linarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg (m:ℝ)),
      mul_nonneg (sq_nonneg (beta m)) hw.le,sq_nonneg ((m:ℝ)-1),h]
  · rw [sub_lt_comm,lt_div_iff₀ hd]
    linarith only [mul_lt_mul_of_pos_right hb' (sq_pos_of_pos hp),
      mul_nonneg (mul_nonneg (sub_pos.mpr hb').le
        (show 0 ≤ 1+beta m by linarith only [hb])) hw.le]

private theorem factor (a b β c : ℝ) :
    A a b β ^ 2 + B a b β ^ 2 - C a b ^ 2 - 2*A a b β*B a b β*c =
      a*b*((1-c)*(2*den (a+b) β (a*b)) - (2*(a+b)^2+a*b)) := by
  unfold A B C den
  ring

theorem sufficient (m : ℕ) (hm : 2 ≤ m) (a b c : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (he : a+b=m) (hc : threshold m ≤ c) :
    A a b (beta m)^2 + B a b (beta m)^2 - C a b^2 ≤
      2*A a b (beta m)*B a b (beta m)*c := by
  have hd := den_pos m hm
  have hw : (m:ℝ)-1 ≤ a*b := by
    linarith only [he,mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  have hβ := beta_nonneg m (by omega)
  have hβ' := beta_le_one m (by omega)
  have hap : 0 < a := by linarith only [ha]
  have hbp : 0 < b := by linarith only [hb]
  have h₀ : (1-c)*(2*den m (beta m) ((m:ℝ)-1)) ≤ 2*(m:ℝ)^2+((m:ℝ)-1) := by
    rw [← le_div_iff₀ (mul_pos (by norm_num) hd)]
    exact sub_le_comm.mp hc
  have hx : 0 ≤ den m (beta m) (a*b) := by unfold den; positivity
  have hg := mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hβ')
    (show 0 ≤ 1+2*beta m by positivity)) (sq_nonneg (m:ℝ))) (sub_nonneg.mpr hw)
  have h₁ : (1-c)*(2*den m (beta m) (a*b)) ≤ 2*(m:ℝ)^2+a*b := by
    apply le_of_mul_le_mul_left _ hd
    have h₂ := mul_le_mul_of_nonneg_right h₀ hx
    unfold den at h₂ ⊢
    linarith only [h₂,hg]
  rw [← sub_nonpos,factor,he]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_pos hap hbp).le (sub_nonpos.mpr h₁)

theorem necessary (m : ℕ) (hm : 2 ≤ m) (c : ℝ) (hc : c < threshold m) :
    let a := (m:ℝ)-1
    C a 1 ^ 2 < A a 1 (beta m)^2 + B a 1 (beta m)^2 - 2*A a 1 (beta m)*B a 1 (beta m)*c := by
  have hd := den_pos m hm
  have h : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  have hw : 0 < (m:ℝ)-1 := by linarith only [h]
  have h₀ : 2*(m:ℝ)^2+((m:ℝ)-1) < (1-c)*(2*den m (beta m) ((m:ℝ)-1)) := by
    rw [← div_lt_iff₀ (mul_pos (by norm_num) hd)]
    exact lt_sub_comm.mp hc
  have h₁ := factor ((m:ℝ)-1) 1 (beta m) c
  rw [sub_add_cancel,mul_one] at h₁
  dsimp only
  linarith only [h₁,mul_pos hw (sub_pos.mpr h₀)]

#print axioms threshold_bounds
#print axioms sufficient
#print axioms necessary
end Balanced.Single
