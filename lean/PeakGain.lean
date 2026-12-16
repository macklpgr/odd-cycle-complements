import PeakData
import Strip

/-!
# A monotone normalization on the entire far chain

A = (a+b)a + βab weights the signed change of U−ρV. These weights increase
all the way across the block. A central vertex is no longer required.
-/
open Set
noncomputable section
namespace Balanced

/-- The two coefficient inequalities for the two possible signs. -/
theorem peak_coefficients (a b r β ρ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hβ : 0 ≤ β) (hβ' : β ≤ 1) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1/2)
    (hr : r*b ≤ a) (h : β-r ≤ ρ*(1+β+r)) :
    (a+b)*b + β*a*b - ρ*((a+b)*a + β*a*b) ≤ (a+b)^2 - a*b ∧
    3*β*a*b - (a+b)*b + ρ*((a+b)*a + β*a*b) ≤ (a+b)^2 - a*b := by
  have hab := mul_nonneg ha hb
  constructor
  · have hx := mul_nonneg (mul_nonneg ha (show 0 ≤ 1+ρ by positivity)) (sub_nonneg.mpr hr)
    linarith only [hx,mul_le_mul_of_nonneg_right h hab]
  · have hA : 0 ≤ (a+b)*a + β*a*b := by positivity
    linarith only [sq_nonneg (a-2*b),mul_le_mul_of_nonneg_right hβ' hab,
      mul_le_mul_of_nonneg_right hρ' hA]

theorem linear_cost (C Z L V : ℝ) (hz : Z ≤ C) (hz' : -Z ≤ C) (hv : |V| ≤ L) :
    Z*V ≤ C*L := by
  have ha := abs_le'.mpr ⟨hz,hz'⟩
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul ha hv (abs_nonneg _) ((abs_nonneg _).trans ha)

theorem peak_arithmetic (a b r β ρ L U V : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hβ : 0 ≤ β) (hβ' : β ≤ 1) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1/2)
    (hr : r*b ≤ a) (h : β-r ≤ ρ*(1+β+r)) (hu : U ≤ L) (hv : |V| ≤ L) :
    ((a+b)*a + β*a*b)*(U-ρ*V) ≤
      ((a+b)^2-a*b)*L + (a+b)*(a*U-b*V) - β*a*b*|U-V| := by
  obtain ⟨h₁,h₂⟩ := peak_coefficients a b r β ρ ha hb hβ hβ' hρ hρ' hr h
  have hp : 0 ≤ β*a*b := by positivity
  rcases le_total U V with hUV|hUV
  · rw [abs_of_nonpos (sub_nonpos.mpr hUV)]
    have hl := linear_cost _ _ _ _ h₁ (by linarith only [h₂,hp]) hv
    linarith only [hl]
  · rw [abs_of_nonneg (sub_nonneg.mpr hUV)]
    have hl := linear_cost ((a+b)^2-a*b-2*β*a*b)
      ((a+b)*b-β*a*b-ρ*((a+b)*a+β*a*b)) L V
      (by linarith only [h₁]) (by linarith only [h₂]) hv
    linarith only [hl,mul_le_mul_of_nonneg_left hu hp]

def peakWeight (m i : ℕ) : ℝ :=
  (m:ℝ)*((i:ℝ)+1) + beta m*((i:ℝ)+1)*((m:ℝ)-(i+1))

theorem peakWeight_pos {m i : ℕ} (hi : i+1 < m) : 0 < peakWeight m i := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hβ := beta_nonneg m (by omega)
  have hmi : (i:ℝ)+1 < m := by exact_mod_cast hi
  unfold peakWeight
  exact add_pos_of_pos_of_nonneg (by positivity)
    (mul_nonneg (by positivity) (sub_nonneg.mpr hmi.le))

theorem peakWeight_step {m i : ℕ} (hi : i+1 < m) :
    peakWeight m i ≤ peakWeight m (i+1) := by
  have hβ := beta_nonneg m (by omega)
  have hβ' := beta_le_one m (by omega)
  have hm : 0 ≤ (m:ℝ) := Nat.cast_nonneg _
  have hmi : (i:ℝ)+2 ≤ m := by exact_mod_cast (show i+2 ≤ m by omega)
  unfold peakWeight
  rw [Nat.cast_succ]
  linarith only [hβ,mul_le_mul_of_nonneg_left hmi hβ,mul_le_mul_of_nonneg_right hβ' hm]

section Metric
variable {X : Type*} [PseudoMetricSpace X]
variable {m i : ℕ} {K r ρ : ℝ}

def peakRate (m i : ℕ) (u v p q : X) : ℝ := gain m i u v p q / peakWeight m i

def potential (ρ : ℝ) (u v p : X) : ℝ := dist p u - ρ*dist p v

theorem potential_le_rate (h : StripBounds m K r ρ) (hρ : ρ ≤ 1/2)
    (hi : i+1 < m) (u v p q : X) :
    potential ρ u v q - potential ρ u v p ≤ peakRate m i u v p q := by
  have hmi : (i:ℝ)+1 < m := by exact_mod_cast hi
  have hr : r*((m:ℝ)-(i+1)) ≤ (i:ℝ)+1 := by
    linarith only [h.r1,mul_nonneg h.r0 (Nat.cast_nonneg i), (Nat.cast_nonneg i : (0:ℝ) ≤ i)]
  have hu := abs_dist_sub_le q p u
  have hv := abs_dist_sub_le q p v
  rw [dist_comm q p] at hu hv
  have ht := peak_arithmetic ((i:ℝ)+1) ((m:ℝ)-(i+1)) r (beta m) ρ _ _ _
    (by positivity) (sub_pos.mpr hmi).le (beta_nonneg _ (by omega)) (beta_le_one _ (by omega))
    h.ρ0 hρ hr h.ratio (le_of_abs_le hu) hv
  unfold peakRate
  rw [le_div_iff₀ (peakWeight_pos hi)]
  dsimp only [potential,peakWeight,gain,edgeGain]
  linarith only [ht]

theorem peakRate_cut (hi : i+1 < m) (u v p q w : X)
    (hs : dist p w + dist w q = dist p q) :
    peakRate m i u v p w + peakRate m i u v w q ≤ peakRate m i u v p q := by
  have h := rate_cut hi u v p q w hs
  unfold rate at h
  rw [← add_div,div_le_div_iff_of_pos_right (weight_pos hi)] at h
  unfold peakRate
  rw [← add_div,div_le_div_iff_of_pos_right (peakWeight_pos hi)]
  exact h

end Metric

section Inner
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem peakRate_of_sixty {m i : ℕ} (hi : i+1 < m) (u v p q : E) (h : seesSixty p q u v) :
    0 ≤ peakRate m i u v p q := by
  have hb : (0:ℝ) ≤ (m:ℝ)-(i+1) := sub_nonneg.mpr (by exact_mod_cast hi.le)
  exact div_nonneg
    (edgeGain_nonneg p q u v _ _ _ (by positivity) hb (beta_le_one m (by omega)) h)
    (peakWeight_pos hi).le

theorem Strip.low_potential {m : ℕ} {u v z : E} (S : Strip m u v z) (p : E)
    (hp : S.contains p) (hl : S.low p) :
    0 ≤ potential S.ρ u v z - potential S.ρ u v p := by
  unfold potential
  linarith only [(S.low_changes p hp hl).2]

#print axioms peak_coefficients
#print axioms peak_arithmetic
#print axioms peakWeight_step
#print axioms potential_le_rate
end Inner
end Balanced
