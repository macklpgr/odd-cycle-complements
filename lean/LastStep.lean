import SiteGeometry

/-!
# Distance loss on a step to a rightmost point

If the distance drops, both endpoint distances are at least R times the
height. Factoring the difference of their squares gives the stronger lower
bound on the signed increment, including zero width and zero length.
-/
open Set
noncomputable section
namespace Balanced.Sites.Band
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (S : Band E)

theorem loss_square (p z a : E) (hax : S.X a ≤ S.X p) (hpz : S.X p ≤ S.X z)
    (ha : S.inside a) (hp : S.inside p) (hz : S.inside z) :
    dist p a^2-dist z a^2 ≤ 2*S.W*dist p z := by
  have hx := (sq_le_sq₀ (sub_nonneg.mpr hax) (sub_nonneg.mpr (hax.trans hpz))).2
    (sub_le_sub hpz (le_refl (S.X a)))
  have h₁ := interval_gap _ _ _ _ hp ha
  have h₂ := interval_gap _ _ _ _ hz ha
  have h₃ : |S.Y p-S.Y z| ≤ dist p z := by
    apply le_of_sq_le_sq _ dist_nonneg
    rw [sq_abs,S.distance]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have ht : |(S.Y p-S.Y a)+(S.Y z-S.Y a)| ≤ 2*S.W := by
    rw [two_mul]
    exact (abs_add_le _ _).trans (add_le_add h₁ h₂)
  have hb := (le_abs_self (((S.Y p-S.Y a)+(S.Y z-S.Y a))*(S.Y p-S.Y z)))
  rw [abs_mul] at hb
  rw [S.distance p a,S.distance z a]
  linarith only [hx,hb.trans (mul_le_mul ht h₃ (abs_nonneg _) (by have := S.width; positivity))]

theorem last_step (p z a : E) (R : ℝ) (hR : 0 < R)
    (hax : S.X a ≤ S.c) (hpx : S.c ≤ S.X p) (hpz : S.X p ≤ S.X z)
    (ha : S.inside a) (hp : S.inside p) (hz : S.inside z) (hdep : R*S.W ≤ S.X z-S.c) :
    -(1/R)*dist p z ≤ dist z a-dist p a := by
  rcases le_or_gt (dist p a) (dist z a) with h|h
  · exact (mul_nonpos_of_nonpos_of_nonneg (by have := div_pos zero_lt_one hR; linarith only [this])
      dist_nonneg).trans (sub_nonneg.mpr h)
  have hza : S.X z-S.X a ≤ dist z a := by
    apply le_of_sq_le_sq _ dist_nonneg
    rw [S.distance]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hd : 2*R*S.W ≤ dist p a+dist z a := by linarith only [hax,hdep,hza,h]
  have hsum : 0 < dist p a+dist z a :=
    add_pos_of_pos_of_nonneg (dist_nonneg.trans_lt h) dist_nonneg
  have hs := S.loss_square p z a (hax.trans hpx) hpz ha hp hz
  have hl : R*(dist p a-dist z a) ≤ dist p z := by
    apply le_of_mul_le_mul_left _ hsum
    linarith only [mul_le_mul_of_nonneg_left hs hR.le,
      mul_le_mul_of_nonneg_right hd (dist_nonneg (x := p) (y := z))]
  apply le_of_mul_le_mul_left _ hR
  have he' : R*(1/R) = 1 := by rw [mul_comm,div_mul_cancel₀ _ hR.ne']
  rw [← mul_assoc,mul_neg,he']
  linarith only [hl]

#print axioms last_step
end Balanced.Sites.Band
