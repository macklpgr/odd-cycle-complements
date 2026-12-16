import FixedPentagon
import FixedEight
import DeepStrip

/-! # Sufficiency at the fixed-size strip threshold -/
open Finset
noncomputable section
namespace Balanced.Fixed
variable {m j : ℕ} {K W t : ℝ}

theorem rho_relation (hm : 3 ≤ m) :
    beta m - 1/((m:ℝ)-1) = rho m*(1+beta m+1/((m:ℝ)-1)) := by
  have h : (3:ℝ) ≤ m := by exact_mod_cast hm
  have h₀ : 0 < (m:ℝ) := by linarith
  have h₁ : 0 < (m:ℝ)-1 := by linarith
  have h₂ := denominator hm
  unfold rho beta
  field_simp
  ring

theorem long_bounds (hm : 9 ≤ m) (hK : cutoff m ≤ K) :
    StripBounds m K (1/((m:ℝ)-1)) (rho m) := by
  have hm' : 3 ≤ m := by omega
  have h : (9:ℝ) ≤ m := by exact_mod_cast hm
  have h₁ : 0 < (m:ℝ)-1 := by linarith
  have h₂ : 3/8 ≤ rho m := by
    rw [rho,le_div_iff₀ (denominator hm')]
    linarith only [h,sq_nonneg ((m:ℝ)-9)]
  obtain ⟨h₃,h₄⟩ := rho_range hm'
  have hh := (cutoff_iff hm').mp hK
  refine ⟨by positivity,(div_mul_cancel₀ _ h₁.ne').le,h₃,by linarith,
    (rho_relation hm').le,hh,?_⟩
  have ha : Real.sqrt 7 ≤ 1323/500 :=
    (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
  have hb : 173/100 ≤ Real.sqrt 3 :=
    (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
  linarith only [ha,hh,mul_le_mul h₂ hb (by norm_num) h₃]

theorem dimensional (hm : 3 ≤ m) (hK : cutoff m ≤ K) (hw : 0 ≤ W) (ht : K*W ≤ t) :
    W+rho m*Real.sqrt (t^2+W^2) ≤ t := by
  have hr := (rho_range hm).1
  have hr' : rho m ≤ 1 := by linarith only [(rho_range hm).2]
  have he := (cutoff_iff hm).mp hK
  have hs : Real.sqrt (t^2+W^2) ≤ (t-K*W)+W*Real.sqrt (K^2+1) := by
    apply shifted_bound _ _ (K*W) W _ (sub_nonneg.mpr ht) (by positivity)
    · rw [sub_add_cancel,Real.sq_sqrt (by positivity)]
    · rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
      exact le_of_eq (by ring)
  linarith only [mul_le_mul_of_nonneg_left hs hr,mul_le_mul_of_nonneg_left he hw,
    mul_nonneg (sub_nonneg.mpr hr') (sub_nonneg.mpr ht)]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {X Y : E →ₗ[ℝ] ℝ} {f : ℕ → E} {u v : E} {c d : ℝ}

theorem separated (hm : 3 ≤ m) (hK : cutoff m ≤ K) (S : PeakData m j f u v X Y c d W K) :
    Short.separated m (f j) X Y c d W := by
  let t := X (f j)-c
  let a := min (Y (f j)-d) (d+W-Y (f j))
  have hy := S.farY j S.peak
  have h₀ : 0 ≤ a := le_min (sub_nonneg.mpr hy.1) (sub_nonneg.mpr hy.2)
  have h₁ : a ≤ W := (min_le_left _ _).trans (by linarith only [hy.2])
  have hu : Real.sqrt (t^2+(W-a)^2) ≤ Real.sqrt (t^2+W^2) :=
    Real.sqrt_le_sqrt (add_le_add le_rfl (pow_le_pow_left₀ (sub_nonneg.mpr h₁)
      (sub_le_self W h₀) 2))
  have hv : t ≤ Real.sqrt (t^2+a^2) :=
    le_of_sq_le_sq (by rw [Real.sq_sqrt (by positivity)]; exact le_add_of_nonneg_right (sq_nonneg _))
      (Real.sqrt_nonneg _)
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hu (rho_range hm).1)).trans
    ((dimensional hm hK S.width S.deep).trans hv)

theorem zero_width (S : PeakData m j f u v X Y c d W K) (hw : W = 0) :
    0 ≤ lowerSum m f u v := by
  have S' : PeakData m j f u v X Y c d W 3 :=
    ⟨S.coords,S.width,S.capU,S.capV,S.farX,S.vertU,S.vertV,S.farY,S.peak,
      by rw [hw,mul_zero]; exact sub_nonneg.mpr (S.farX j S.peak)⟩
  refine le_trans (mul_nonneg (by norm_num : (0:ℝ) ≤ 1/4) ?_) (Deep.quarter_peak S')
  apply sum_nonneg
  intro i hi
  have := mem_range.mp hi
  exact mul_nonneg (weight_pos (show i+1 < m by omega)).le dist_nonneg

theorem strongest (hm : 2 ≤ m) (hK : cutoff m ≤ K) (S : PeakData m j f u v X Y c d W K) :
    0 ≤ lowerSum m f u v := by
  rcases S.width.eq_or_lt with hw|hw
  · exact zero_width S hw.symm
  obtain ⟨k,hk,hmax⟩ := exists_max_image (range m) (fun i => X (f i)) ⟨j,mem_range.mpr S.peak⟩
  have hk' := mem_range.mp hk
  have hl : ∀ i < m, X (f i) ≤ X (f k) := fun i hi => hmax i (mem_range.mpr hi)
  have hd : K*W ≤ X (f k)-c := S.deep.trans (sub_le_sub (hl _ S.peak) le_rfl)
  have hzc := sub_pos.mp ((mul_pos ((cutoff_pos hm).trans_le hK) hw).trans_le hd)
  have replace (R : ℝ) (hR : R ≤ K) : PeakData m k f u v X Y c d W R :=
    ⟨S.coords,S.width,S.capU,S.capV,S.farX,S.vertU,S.vertV,S.farY,hk',
      (mul_le_mul_of_nonneg_right hR hw.le).trans hd⟩
  rcases hm.eq_or_lt with h|h
  · subst m
    exact pentagon (replace two (by simpa only [cutoff,if_pos rfl] using hK)) hzc
  have hm' : 3 ≤ m := h
  by_cases hb : 9 ≤ m
  · exact peak_theorem m k f u v X Y c d W K _ _ hm (replace K le_rfl) (long_bounds hb hK)
      (rho_range hm').2
  have hs := separated hm' hK (replace K le_rfl)
  have S' := replace (aux m) ((aux_bound hm' (by omega)).trans hK)
  by_cases h₈ : m=8
  · subst m
    exact eight S' hzc hl hs
  rw [aux,if_neg h₈] at S'
  exact small_peak m k f u v X Y c d W hm' (by omega) S' hzc hl hs

#print axioms long_bounds
#print axioms dimensional
#print axioms strongest
end Balanced.Fixed
