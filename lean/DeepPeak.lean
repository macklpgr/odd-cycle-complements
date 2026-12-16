import DeepCharge

/-! # Summation towards a deep vertex, with no ordering premise -/
open Finset
noncomputable section
namespace Balanced.Deep

def multiplier (m i : ℕ) : ℝ := min (2*(m:ℝ)*((i:ℝ)+1)) ((m:ℝ)^2/2)

theorem multiplier_step (m i : ℕ) : multiplier m i ≤ multiplier m (i+1) := by
  apply min_le_min _ le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Nat.cast_succ]
  linarith

variable {E : Type*} [MetricSpace E]
variable {m j : ℕ} {T : E → ℝ} {W ρ : ℝ} {u v : E}

def partialLength (m j : ℕ) (f : ℕ → E) := ∑ i ∈ range j, weight m i * edge f i

theorem length_halves (m j : ℕ) (hj : j < m) (f : ℕ → E) :
    partialLength m (m-1) f =
      partialLength m j f + partialLength m (m-1-j) (flipPath (m-1) f) := by
  let G := fun i => weight m i * edge f i
  have hs := sum_range_add G j (m-1-j)
  rw [Nat.add_sub_of_le (show j ≤ m-1 by omega)] at hs
  change (∑ i ∈ range (m-1), G i) = _
  rw [hs]
  unfold partialLength
  congr 1
  rw [← sum_range_reflect (fun i => G (j+i)) (m-1-j)]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  have h₁ : ((m-1-1-i:ℕ):ℝ)+1 = (m:ℝ)-(i+1) := by
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one]
    ring
  dsimp only [G,weight,edge,flipPath]
  rw [show j+(m-1-j-1-i) = m-1-1-i by omega, h₁, sub_sub_cancel,
    show m-1-i = m-1-1-i+1 by omega,show m-1-(i+1) = m-1-1-i by omega,
    dist_comm (f (m-1-1-i)),mul_comm ((m:ℝ)-(i+1))]

theorem half (f : ℕ → E) (S : Tube T W ρ u v (f j)) (hj : j < m)
    (hf : ∀ i, i ≤ j → Inside T W u v (f i)) :
    (2*ρ-1)*partialLength m j f ≤ halfGain m j f u v := by
  let R := fun i => truncated ρ u v (f j) (f i)
  have hs (i : ℕ) (hi : i ≤ j) : 0 ≤ ∑ k ∈ Ico i j, change R k := by
    have he (n : ℕ) : ∑ k ∈ range n, change R k = R n - R 0 := sum_range_sub R n
    rw [sum_Ico_eq_sub _ hi,he,he,sub_sub_sub_cancel_right]
    apply sub_nonneg.mpr
    unfold R truncated
    rw [min_self]
    exact min_le_right _ _
  have hw := weighted_nonneg j (multiplier m) (change R) (le_min (by positivity) (by positivity))
    (fun i _ => multiplier_step m i) hs
  have hb : ∑ i ∈ range j, (multiplier m i * change R i +
      (2*ρ-1)*(weight m i*edge f i)) ≤ halfGain m j f u v := by
    apply sum_le_sum
    intro i hi
    have hi' := mem_range.mp hi
    have hm' : (i:ℝ)+1 < m := by exact_mod_cast (show i+1 < m by omega)
    have h := S.charge _ _ (hf i hi'.le) (hf (i+1) hi') ((i:ℝ)+1)
      ((m:ℝ)-(i+1)) (beta m) (by positivity) (sub_pos.mpr hm') (beta_le_one m (by omega))
    rw [factor,show (i:ℝ)+1+((m:ℝ)-(i+1))=m by ring] at h
    exact h
  rw [sum_add_distrib,← mul_sum] at hb
  exact (le_add_of_nonneg_left hw).trans hb

theorem quantitative_peak (m j : ℕ) (f : ℕ → E) (u v : E)
    (hj : j < m) (S : Tube T W ρ u v (f j)) (hf : ∀ i < m, Inside T W u v (f i)) :
    (2*ρ-1)*partialLength m (m-1) f ≤ lowerSum m f u v := by
  have hk : m-1-j < m := by omega
  have he : flipPath (m-1) f (m-1-j) = f j := by
    rw [flipPath,show m-1-(m-1-j) = j by omega]
  have S' : Tube T W ρ v u (flipPath (m-1) f (m-1-j)) := by rw [he]; exact S.flip
  rw [lower_halves m j hj, length_halves m j hj,mul_add]
  exact add_le_add (half f S hj (fun i hi => hf i (by omega)))
    (half _ S' hk (fun i _ => (hf (m-1-i) (by omega)).flip))

theorem quantitative_energy (m j : ℕ) (f : ℕ → E) (u v : E)
    (hj : j < m) (S : Tube T W ρ u v (f j)) (hf : ∀ i < m, Inside T W u v (f i)) :
    (2*ρ-1)*partialLength m (m-1) f ≤ energy m f u v :=
  (quantitative_peak m j f u v hj S hf).trans (lowerSum_le_energy _ _ _ _)

#print axioms length_halves
#print axioms quantitative_peak
#print axioms quantitative_energy
end Balanced.Deep
