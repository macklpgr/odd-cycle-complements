import SingleCone
import Lower

/-! # One point on each far edge certifies the full finite energy -/
open Finset
noncomputable section
namespace Balanced.Single

def A (a b β : ℝ) : ℝ := (a+b)*a+β*a*b
def B (a b β : ℝ) : ℝ := (a+b)*b+β*a*b
def C (a b : ℝ) : ℝ := (a+b)^2-a*b

theorem coefficients (a b β : ℝ) (ha : 0 < a) (hb : 0 < b) (hβ : 0 ≤ β) :
    0 < A a b β ∧ 0 < B a b β ∧ 0 < C a b ∧
      A a b β ≤ B a b β+C a b ∧ B a b β ≤ A a b β+C a b := by
  unfold A B C
  refine ⟨by positivity,by positivity,?_,?_,?_⟩
  · linarith only [sq_nonneg a,sq_nonneg b,mul_pos ha hb]
  · linarith only [sq_nonneg b,mul_pos ha hb]
  · linarith only [sq_nonneg a,mul_pos ha hb]

theorem beta_half (m : ℕ) (hm : 2 ≤ m) : 1/2 ≤ beta m := by
  have h : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  rw [beta,le_div_iff₀ (by linarith only [h] : (0:ℝ) < m)]
  linarith only [h]

variable {E : Type*} [MetricSpace E]

/-- Only the sign with the larger radial coefficients requires geometry. -/
theorem gain (hc : Comparison E) (x y u v : E) (a b β : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hβ : 1/2 ≤ β) (hβ' : β ≤ 1)
    (h : Test x y u v (A a b β) (B a b β) (C a b)) :
    0 ≤ edgeGain x y u v a b β := by
  dsimp only [edgeGain]
  rcases le_total (dist y u-dist x u) (dist y v-dist x v) with ht|ht
  · rw [abs_of_nonpos (sub_nonpos.mpr ht)]
    obtain ⟨hA,hB,hC,h₁,h₂⟩ := coefficients a b β ha hb (by linarith only [hβ])
    have hs := h.signed hc hA hB hC.le h₁ h₂
    unfold A B C at hs
    linarith only [hs]
  · rw [abs_of_nonneg (sub_nonneg.mpr ht)]
    have hw := mul_pos ha hb
    have hA : 0 ≤ (a+b)*a-β*a*b := by
      linarith only [sq_nonneg a,mul_le_mul_of_nonneg_right hβ' hw.le]
    have hB : 0 ≤ (a+b)*b-β*a*b := by
      linarith only [sq_nonneg b,mul_le_mul_of_nonneg_right hβ' hw.le]
    have hC := mul_nonneg (show 0 ≤ 2*β-1 by linarith only [hβ]) hw.le
    have hu : 0 ≤ dist x y+(dist y u-dist x u) := by linarith only [dist_triangle x y u]
    have hv : 0 ≤ dist x y-(dist y v-dist x v) := by linarith only [dist_triangle_left y v x]
    linarith only [mul_nonneg hA hu,mul_nonneg hB hv,
      mul_nonneg hC (dist_nonneg (x := x) (y := y))]

def Certificate (m : ℕ) (f : ℕ → E) (u v : E) : Prop :=
  ∀ i ∈ range (m-1),
    let a : ℝ := (i:ℝ)+1
    let b : ℝ := (m:ℝ)-a
    Test (f i) (f (i+1)) u v (A a b (beta m)) (B a b (beta m)) (C a b)

theorem Certificate.lower (hc : Comparison E) {m : ℕ} {f : ℕ → E} {u v : E}
    (hm : 2 ≤ m) (h : Certificate m f u v) : 0 ≤ lowerSum m f u v := by
  apply sum_nonneg
  intro i hi
  have ht : (i:ℝ)+1 < m := by
    exact_mod_cast (show i+1 < m by have := mem_range.mp hi; omega)
  exact gain hc _ _ _ _ _ _ _ (by positivity) (sub_pos.mpr ht)
    (beta_half m hm) (beta_le_one m (by omega)) (h i hi)

theorem Certificate.energy_nonneg (hc : Comparison E) {m : ℕ} {f : ℕ → E} {u v : E}
    (hm : 2 ≤ m) (h : Certificate m f u v) : 0 ≤ energy m f u v :=
  (h.lower hc hm).trans (lowerSum_le_energy _ _ _ _)

#print axioms gain
#print axioms Certificate.lower
#print axioms Certificate.energy_nonneg
end Balanced.Single
