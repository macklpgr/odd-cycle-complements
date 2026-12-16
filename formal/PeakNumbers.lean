import Aspect
import NumericCore

/-! # Four rational depth estimates cover every m ≥ 7 -/
noncomputable section
namespace OddCycle
variable {m n : ℕ} {η H : ℝ}

theorem eta_ceiling (hn : n = 2*m+1) (hm : 2 ≤ m)
    (hi : η ≤ 1/2) (hd : DetBound m n η)
    (h : 2*(2*(m:ℝ)-1) ≤
      ((2*(m:ℝ)+1)*(4*(m:ℝ)-1)-2*(2*(m:ℝ)-1)) * (H*(1-H))) : η < H := by
  unfold DetBound at hd
  rw [show (n:ℝ) = 2*(m:ℝ)+1 by exact_mod_cast hn] at hd
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hb : 0 ≤ (2*(m:ℝ)+1)*(4*(m:ℝ)-1)-2*(2*(m:ℝ)-1) := by
    linarith only [sq_nonneg ((m:ℝ)-2),hm']
  by_contra! he
  have ht : H*(1-H) ≤ η*(1-η) := by
    linarith only [mul_nonneg (sub_nonneg.mpr he)
      (show 0 ≤ 1-H-η by linarith only [hi,he])]
  exact hd.not_ge (h.trans (mul_le_mul_of_nonneg_left ht hb))

variable [NeZero n] {p : Fin n → Plane} (F : Frame p)

theorem Frame.depth (hp : BoundaryOrder p) (hn : n = 2*m+1)
    (hm : 2 ≤ m) (hh : Hard m p) (k H : ℝ) (hH : H ≤ 1) (hK : 4*k^2*H ≤ (1-H)^2)
    (h : 2*(2*(m:ℝ)-1) ≤
      ((2*(m:ℝ)+1)*(4*(m:ℝ)-1)-2*(2*(m:ℝ)-1)) * (H*(1-H))) :
    k * span (fun i => F.Y (p i)) ≤ span (fun i => F.X (p i)) / 2 :=
  F.aspect hp k H (eta_ceiling hn hm F.axes.hi (F.determinant hn hm hh) h).le hH hK

theorem Frame.peak_numbers (hp : BoundaryOrder p) (hn : n = 2*m+1)
    (hm : 7 ≤ m) (hh : Hard m p) :
    ∃ k r ρ : ℝ, Balanced.StripBounds m k r ρ ∧ ρ ≤ 1/2 ∧
      k * span (fun i => F.Y (p i)) ≤ span (fun i => F.X (p i)) / 2 := by
  have hm' : 2 ≤ m := by omega
  have hpos : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  rcases (show m = 7 ∨ (8 ≤ m ∧ m ≤ 9) ∨ (10 ≤ m ∧ m ≤ 11) ∨ 12 ≤ m by omega) with h|h|h|h
  · subst m
    refine ⟨1.70065,1/6,29/85,?_,by norm_num,?_⟩
    · apply Numeric.strip_bounds <;> norm_num [Balanced.beta]
    · apply F.depth hp hn hm' hh _ 0.0741 <;> norm_num
  · have hlo : (8:ℝ) ≤ m := by exact_mod_cast h.1
    have hup : (m:ℝ) ≤ 9 := by exact_mod_cast h.2
    have hb : Balanced.beta m ≤ 8/9 := by
      rw [Balanced.beta,div_le_iff₀ hpos]
      linarith only [hup]
    refine ⟨1.8,1/8,0.38,?_,by norm_num,?_⟩
    · apply Numeric.strip_bounds <;> norm_num <;> linarith only [hup,hb]
    · apply F.depth hp hn hm' hh _ 0.065 <;> norm_num
      linarith only [hlo,sq_nonneg ((m:ℝ)-8)]
  · have hlo : (10:ℝ) ≤ m := by exact_mod_cast h.1
    have hup : (m:ℝ) ≤ 11 := by exact_mod_cast h.2
    have hb : Balanced.beta m ≤ 10/11 := by
      rw [Balanced.beta,div_le_iff₀ hpos]
      linarith only [hup]
    refine ⟨2,1/10,0.405,?_,by norm_num,?_⟩
    · apply Numeric.strip_bounds <;> norm_num <;> linarith only [hup,hb]
    · apply F.depth hp hn hm' hh _ 0.052 <;> norm_num
      linarith only [hlo,sq_nonneg ((m:ℝ)-10)]
  · have hlo : (12:ℝ) ≤ m := by exact_mod_cast h
    refine ⟨2.22,0,1/2,?_,by norm_num,?_⟩
    · apply Numeric.strip_bounds <;> norm_num
      linarith only [Balanced.beta_le_one m (by omega)]
    · apply F.depth hp hn hm' hh _ 0.043 <;> norm_num
      linarith only [hlo,sq_nonneg ((m:ℝ)-12)]

#print axioms Frame.peak_numbers
end OddCycle
