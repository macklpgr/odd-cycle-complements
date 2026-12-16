import Balance
import RigidityCap

/-! # Exact accounting for the two possible collapse endpoints -/
open Finset
noncomputable section

namespace Balanced.Rigid

theorem exchange_identity (m : ℕ) (h U V : ℕ → ℝ) (k : ℝ)
    (hd : ∀ i j, (U i - V i) - (U j - V j) = k*(h j - h i)) :
    ∑ i ∈ range m, ∑ j ∈ range m, selectScore (h i) (U j) (V j) =
      (m:ℝ) * ∑ i ∈ range m, selectScore (h i) (U i) (V i) - k * crossingSum m h := by
  let Z := fun i j => selectScore (h i) (U j) (V j)
  let W := fun i j => cross (h i) (h j)
  have hpair : ∀ i j, Z i j + Z j i = Z i i + Z j j - k*(W i j + W j i) :=
    fun i j => select_exchange _ _ _ _ _ _ _ (hd i j)
  have hs := sum_congr (show range m = range m from rfl)
    (fun i _ => sum_congr (show range m = range m from rfl) (fun j _ => hpair i j))
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum] at hs
  have hW : (∑ i ∈ range m, ∑ j ∈ range m, W j i) = ∑ i ∈ range m, ∑ j ∈ range m, W i j :=
    sum_comm
  have hZ : (∑ i ∈ range m, ∑ j ∈ range m, Z j i) = ∑ i ∈ range m, ∑ j ∈ range m, Z i j :=
    sum_comm
  rw [hW,hZ] at hs
  change ∑ i ∈ range m, ∑ j ∈ range m, Z i j =
    (m:ℝ) * ∑ i ∈ range m, Z i i - k * (∑ i ∈ range m, ∑ j ∈ range m, W i j)
  linarith only [hs]

section Metric
variable {X : Type*} [PseudoMetricSpace X]

def selected (m : ℕ) (f q : ℕ → X) (i : ℕ) :=
  selectScore (imbalance f (q 0) (q m) i) (collapsed m q (f i) (q 0)) (collapsed m q (f i) (q m))

theorem mixed_identity (m : ℕ) (hm : 0 < m) (f q : ℕ → X) :
    ∑ i ∈ range m, selectScore (imbalance f (q 0) (q m) i)
      (score m f q (q 0)) (score m f q (q m)) =
    (m:ℝ)*energy m f (q 0) (q m) + ∑ i ∈ range m, selected m f q i := by
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  let h := imbalance f (q 0) (q m)
  let U := fun i => collapsed m q (f i) (q 0)
  let V := fun i => collapsed m q (f i) (q m)
  let z := fun i => selectScore (h i) (score m f q (q 0)) (score m f q (q m))
  let C := common m f (q 0) (q m)
  have hr : (∑ i ∈ range m, ∑ j ∈ range m, selectScore (h i) (U j) (V j)) =
      ∑ i ∈ range m, (m:ℝ)*(z i - C) := by
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : h i ≤ 0
    · simp only [z, selectScore, if_pos hi]
      exact collapse_average m f q (q 0)
    · simp only [z, selectScore, if_neg hi]
      exact collapse_average m f q (q m)
  rw [exchange_identity m h U V ((m:ℝ)*((m:ℝ)-1))
    (fun i j => collapsed_difference m q (f i) (f j) (q 0) (q m)), ← mul_sum,
    sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at hr
  have hc : (m:ℝ)^2 * beta m = (m:ℝ)*((m:ℝ)-1) := by
    unfold beta
    field_simp
  rw [← hc] at hr
  change ∑ i ∈ range m, z i = (m:ℝ)*(C-beta m*crossingSum m h) +
    ∑ i ∈ range m, selectScore (h i) (U i) (V i)
  apply mul_left_cancel₀ hm'.ne'
  linarith only [hr]

theorem mixed_bound (m : ℕ) (hm : 0 < m) (f q : ℕ → X) (δ : ℝ)
    (hu : score m f q (q 0) ≤ δ) (hv : score m f q (q m) ≤ δ) :
    (m:ℝ)*energy m f (q 0) (q m) + ∑ i ∈ range m, selected m f q i ≤ (m:ℝ)*δ := by
  rw [← mixed_identity m hm]
  refine le_trans (sum_le_sum (g := fun _ => δ) fun i _ => ?_) ?_
  · unfold selectScore
    split <;> assumption
  · simp

end Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem selected_nonneg (m : ℕ) (f q : ℕ → E) (i : ℕ) : 0 ≤ selected m f q i := by
  unfold selected selectScore imbalance toPoint
  split
  · rename_i h
    exact collapsed_nearer_start m q (f i) (sub_nonpos.mp h)
  · rename_i h
    exact collapsed_nearer_end m q (f i) (sub_pos.mp (lt_of_not_ge h)).le

theorem all_zero (m : ℕ) (hm : 0 < m) (f q : ℕ → E)
    (hu : score m f q (q 0) ≤ 0) (hv : score m f q (q m) ≤ 0)
    (he : 0 ≤ energy m f (q 0) (q m)) : ∀ i < m, selected m f q i ≤ 0 := by
  have hs := mixed_bound m hm f q 0 hu hv
  intro i hi
  apply le_trans (single_le_sum (s := range m)
    (fun j _ => selected_nonneg m f q j) (mem_range.mpr hi))
  linarith only [hs,mul_nonneg (Nat.cast_nonneg m) he]

theorem cap_structure (m : ℕ) (hm : 2 ≤ m) (f q : ℕ → E)
    (hz : ∀ i < m, selected m f q i ≤ 0) :
    crossingSum m (imbalance f (q 0) (q m)) = 0 ∧
      ((∀ i < m, q i = q 0) ∨ (∀ i < m, q (i+1) = q m)) := by
  let h := imbalance f (q 0) (q m)
  have hu (i : ℕ) (hi : i < m) (hi' : h i ≤ 0) : ∀ k < m, q (k+1) = q m := by
    have hh := hz i hi
    rw [selected, selectScore, if_pos hi'] at hh
    exact fun k hk => cap_zero_start m q (f i) (sub_nonpos.mp hi') hh (k+1) (by omega) hk
  have hv (i : ℕ) (hi : i < m) (hi' : ¬ h i ≤ 0) : ∀ k < m, q k = q 0 := by
    have hh := hz i hi
    rw [selected, selectScore, if_neg hi'] at hh
    exact cap_zero_end m q (f i) (sub_pos.mp (lt_of_not_ge hi')).le hh
  constructor
  · apply sum_eq_zero
    intro i hi
    apply sum_eq_zero
    intro j hj
    apply if_neg
    rintro ⟨h₁,h₂⟩
    have hh := hu i (mem_range.mp hi) h₁ 0 (by omega)
    have hg := hv j (mem_range.mp hj) (not_le.mpr h₂) 1 (by omega)
    have hc : q 0 = q m := hg.symm.trans hh
    simp only [imbalance, hc, sub_self, lt_self_iff_false] at h₂
  · by_cases hi : h 0 ≤ 0
    · exact Or.inr (hu 0 (by omega) hi)
    · exact Or.inl (hv 0 (by omega) hi)

#print axioms mixed_identity
#print axioms cap_structure
end Balanced.Rigid
