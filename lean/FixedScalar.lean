import SmallData
import StripScalar

/-! # Scalar thresholds for a fixed number of far vertices -/
noncomputable section
namespace Balanced.Fixed

def r := (1+Real.sqrt 201)/100
def s := Real.sqrt (1-r^2)
def q := r*s/(1+r)
def two := s/(1+2*r)
def offset := r/(1+2*r)

theorem r_range : 3/20 ≤ r ∧ r ≤ 31/200 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 201)
  have hp := Real.sqrt_nonneg 201
  have h₁ : 14 ≤ Real.sqrt 201 :=
    (sq_le_sq₀ (by norm_num) hp).mp (by linarith only [h])
  have h₂ : Real.sqrt 201 ≤ 29/2 :=
    (sq_le_sq₀ hp (by norm_num)).mp (by linarith only [h])
  unfold r
  constructor <;> linarith only [h₁,h₂]

theorem r_pos : 0 < r := by linarith only [r_range.1]

theorem r_eq : 50*r^2 = 1+r := by
  unfold r
  linarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 201)]

theorem s_pos : 0 < s := by
  apply Real.sqrt_pos.mpr
  linarith only [pow_le_pow_left₀ r_pos.le r_range.2 2]

theorem s_sq : s^2 = 1-r^2 := Real.sq_sqrt
  (by linarith only [pow_le_pow_left₀ r_pos.le r_range.2 2])

theorem q_sq : q^2+r^2 = 1/5^2 := by
  have hr := r_pos
  unfold q
  field_simp
  rw [s_sq]
  linarith only [r_eq,congrArg (fun z => r*z) r_eq]

theorem contact : (s+q)*two = 1-r := by
  have hr := r_pos
  unfold q two
  field_simp
  linarith only [s_sq,congrArg (fun z => r*z) s_sq]

theorem two_lower : 3/4 < two := by
  have hr := r_pos
  rw [two,lt_div_iff₀ (by positivity : (0:ℝ)<1+2*r)]
  apply (sq_lt_sq₀ (by positivity) s_pos.le).mp
  linarith only [s_sq,r_range.2,pow_le_pow_left₀ hr.le r_range.2 2]

theorem offset_range : 0 < offset ∧ offset < 1/2 := by
  have hr := r_pos
  unfold offset
  exact ⟨by positivity, (div_lt_iff₀ (by positivity : 0 < 1+2*r)).mpr (by linarith)⟩

theorem contact_distances :
    two^2+offset^2 = (1/(1+2*r))^2 ∧
    two^2+(1-offset)^2 = (10*r/(1+2*r))^2 := by
  have hr := r_pos
  unfold two offset
  constructor <;> field_simp <;> linarith only [s_sq,r_eq]

def root (a : ℝ) := (1+a*Real.sqrt (2-a^2))/(1-a^2)

def cutoff (m : ℕ) := if m=2 then two else root (rho m)

theorem increasing {X Z a : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (hx : X ≤ 1+a*Real.sqrt (X^2+1)) (hz : 1+a*Real.sqrt (Z^2+1) ≤ Z) :
    X ≤ Z := by
  by_contra! h
  have hl : Real.sqrt (X^2+1) ≤ (X-Z)+Real.sqrt (Z^2+1) := by
    apply shifted_bound _ _ Z 1 _ (sub_nonneg.mpr h.le) (Real.sqrt_nonneg _)
    · rw [sub_add_cancel,Real.sq_sqrt (by positivity),one_pow]
    · rw [Real.sq_sqrt (by positivity),one_pow,add_comm]
  linarith only [hx,hz,mul_le_mul_of_nonneg_left hl ha,
    mul_pos (sub_pos.mpr ha') (sub_pos.mpr h)]

theorem depth_weaken {X Z a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hx : 1+a*Real.sqrt (X^2+1) ≤ X) (hz : X ≤ Z) :
    1+a*Real.sqrt (Z^2+1) ≤ Z := by
  have hl : Real.sqrt (Z^2+1) ≤ (Z-X)+Real.sqrt (X^2+1) := by
    apply shifted_bound _ _ X 1 _ (sub_nonneg.mpr hz) (Real.sqrt_nonneg _)
    · rw [sub_add_cancel,Real.sq_sqrt (by positivity),one_pow]
    · rw [Real.sq_sqrt (by positivity),one_pow,add_comm]
  linarith only [hx,mul_le_mul_of_nonneg_left hl ha,
    mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hz)]

theorem root_eq {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) :
    1+a*Real.sqrt ((root a)^2+1) = root a := by
  have h : a^2 < 1 := by linarith only [pow_lt_pow_left₀ ha' ha (by decide : 2 ≠ 0)]
  have hp := sub_pos.mpr h
  have hr : (1-a^2)*root a = 1+a*Real.sqrt (2-a^2) := mul_div_cancel₀ _ hp.ne'
  have h₁ : 1 ≤ root a := by
    rw [root,le_div_iff₀ hp]
    linarith only [sq_nonneg a,mul_nonneg ha (Real.sqrt_nonneg (2-a^2))]
  have h₂ : ((1-a^2)*root a-1)^2 = a^2*(2-a^2) := by
    rw [hr,add_sub_cancel_left,mul_pow,Real.sq_sqrt (by linarith only [h])]
  rw [add_comm,← eq_sub_iff_add_eq]
  apply (sq_eq_sq₀ (by positivity) (sub_nonneg.mpr h₁)).mp
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  apply mul_left_cancel₀ hp.ne'
  linarith only [h₂]

theorem root_iff {a K : ℝ} (ha : 0 ≤ a) (ha' : a < 1) :
    root a ≤ K ↔ 1+a*Real.sqrt (K^2+1) ≤ K :=
  ⟨depth_weaken ha ha'.le (root_eq ha ha').le,increasing ha ha' (root_eq ha ha').ge⟩

variable {m : ℕ}

theorem denominator (hm : 3 ≤ m) : 0 < 2*(m:ℝ)^2-2*m+1 := by
  have h : (3:ℝ) ≤ m := by exact_mod_cast hm
  linarith only [sq_nonneg ((m:ℝ)-1),h]

theorem rho_range (hm : 3 ≤ m) : 0 ≤ rho m ∧ rho m ≤ 1/2 := by
  have h : (3:ℝ) ≤ m := by exact_mod_cast hm
  unfold rho
  constructor
  · exact div_nonneg (by linarith only [sq_nonneg ((m:ℝ)-3),h]) (denominator hm).le
  · rw [div_le_iff₀ (denominator hm)]
    linarith only [h]

theorem cutoff_iff (hm : 3 ≤ m) {K : ℝ} :
    cutoff m ≤ K ↔ 1+rho m*Real.sqrt (K^2+1) ≤ K := by
  obtain ⟨h₁,h₂⟩ := rho_range hm
  rw [cutoff,if_neg (by omega)]
  exact root_iff h₁ (by linarith)

theorem cutoff_pos (hm : 2 ≤ m) : 0 < cutoff m := by
  rcases hm.eq_or_lt with h|h
  · rw [← h,cutoff,if_pos rfl]
    linarith only [two_lower]
  · have ht := (cutoff_iff h).mp (le_refl (cutoff m))
    exact (add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (rho_range h).1 (Real.sqrt_nonneg _))).trans_le ht

def aux (m : ℕ) : ℝ := if m=8 then 8/5 else smallR m

theorem aux_bound (hm : 3 ≤ m) (hm' : m ≤ 8) : aux m ≤ cutoff m := by
  obtain ⟨h₁,h₂⟩ := rho_range hm
  apply increasing h₁ (by linarith only [h₂]) _ ((cutoff_iff hm).mp le_rfl)
  rw [add_comm, ← sub_le_iff_le_add]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  rcases (show m=3 ∨ m=4 ∨ m=5 ∨ m=6 ∨ m=7 ∨ m=8 by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [aux,smallR,rho]

#print axioms contact
#print axioms contact_distances
#print axioms cutoff_iff
#print axioms aux_bound
end Balanced.Fixed
