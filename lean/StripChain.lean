import StripGain

/-!
# Controlling one oriented half of the far chain

For a low start the signed estimate telescopes all the way to the central
vertex. For a high start, the next edge is free until the first crossing of
the threshold. Thus unimodality of the projection is unnecessary.
-/
open Finset
noncomputable section
namespace Balanced

theorem weighted_tail (n : ℕ) (w g : ℕ → ℝ)
    (hw : ∀ i, i+1 < n → w i ≤ w (i+1))
    (hg : ∀ i, i ≤ n → 0 ≤ ∑ k ∈ Ico i n, g k)
    (i : ℕ) (hi : i ≤ n) :
    w i * (∑ k ∈ Ico i n, g k) ≤ ∑ k ∈ Ico i n, w k * g k := by
  induction hi using Nat.decreasingInduction with
  | self => simp
  | of_succ i hi ih =>
    rw [sum_eq_sum_Ico_succ_bot hi, sum_eq_sum_Ico_succ_bot hi (fun k => w k * g k),
      mul_add]
    apply add_le_add_left
    rcases (show i+1 ≤ n from hi).eq_or_lt with h|h
    · rw [h]
      simp
    · exact (mul_le_mul_of_nonneg_right (hw i h) (hg (i+1) h.le)).trans ih

theorem weighted_nonneg (n : ℕ) (w g : ℕ → ℝ) (hw₀ : 0 ≤ w 0)
    (hw : ∀ i, i+1 < n → w i ≤ w (i+1))
    (hg : ∀ i, i ≤ n → 0 ≤ ∑ k ∈ Ico i n, g k) :
    0 ≤ ∑ k ∈ range n, w k * g k := by
  have h := (mul_nonneg hw₀ (hg 0 (Nat.zero_le n))).trans
    (weighted_tail n w g hw hg 0 (Nat.zero_le n))
  simpa only [sum_Ico_eq_sum_range,Nat.sub_zero,zero_add] using h

def edgeRate {X : Type*} [PseudoMetricSpace X] (m : ℕ) (f : ℕ → X) (u v : X) (k : ℕ) : ℝ :=
  rate m k u v (f k) (f (k+1))

def halfGain {X : Type*} [PseudoMetricSpace X] (m j : ℕ) (f : ℕ → X) (u v : X) : ℝ :=
  ∑ i ∈ range j, gain m i u v (f i) (f (i+1))

theorem pay_le_suffix {X : Type*} [PseudoMetricSpace X]
    {m j : ℕ} {K r ρ : ℝ} (h : StripBounds m K r ρ) (hj : j < m)
    (f : ℕ → X) (u v : X) (i : ℕ) (hi : i ≤ j) :
    pay m r u v (f i) (f j) ≤ ∑ k ∈ Ico i j, edgeRate m f u v k := by
  induction hi using Nat.decreasingInduction with
  | self => simp [pay]
  | of_succ i hi ih =>
    rw [sum_eq_sum_Ico_succ_bot hi]
    refine (pay_compose m r h.r0 u v (f i) (f (i+1)) (f j)).trans ?_
    exact add_le_add (pay_le_rate h (show i+1 < m by omega) _ _ _ _) ih

section Inner
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m j : ℕ} {u v : E}

theorem suffix_nonneg (f : ℕ → E) (S : Strip m u v (f j)) (hj : j < m)
    (hf : ∀ i, i ≤ j → S.contains (f i)) (i : ℕ) (hi : i ≤ j) :
    0 ≤ ∑ k ∈ Ico i j, edgeRate m f u v k := by
  induction hi using Nat.decreasingInduction with
  | self => simp
  | of_succ i hi ih =>
    have h₀ := hf i hi.le
    have h₁ := hf (i+1) hi
    have hmi : i+1 < m := by omega
    have hm : 0 < m := by omega
    by_cases hx : S.low (f i)
    · exact (S.low_pay hm _ h₀ hx).trans (pay_le_suffix S.bounds hj f u v i hi.le)
    rw [sum_eq_sum_Ico_succ_bot hi]
    by_cases hy : S.low (f (i+1))
    · obtain ⟨t,ht,he⟩ := S.crossing _ _ hx hy
      let p := onEdge (f i) (f (i+1)) t
      have hp : S.contains p := S.contains_onEdge h₀ h₁ t ht
      have hleft := rate_of_sixty hmi u v (f i) p (S.high_edge _ _ h₀ hp hx he.ge)
      have hcut := rate_cut hmi u v (f i) (f (i+1)) p (onEdge_dist_add _ _ t ht)
      have hright := S.low_pay hm p hp he.le
      have htri := pay_compose m S.r S.bounds.r0 u v p (f (i+1)) (f j)
      have hp' := pay_le_rate S.bounds hmi u v p (f (i+1))
      have ht' := pay_le_suffix S.bounds hj f u v (i+1) hi
      change 0 ≤ rate m i u v (f i) (f (i+1)) + _
      linarith only [hleft,hcut,hright,htri,hp',ht']
    · have hhigh := S.high_edge _ _ h₀ h₁ hx (le_of_not_ge hy)
      exact add_nonneg (rate_of_sixty hmi u v _ _ hhigh) ih

theorem half_nonneg (f : ℕ → E) (S : Strip m u v (f j)) (hm : 2 ≤ m) (hj : 2*j ≤ m)
    (hf : ∀ i, i ≤ j → S.contains (f i)) :
    0 ≤ halfGain m j f u v := by
  have hjm : j < m := by omega
  have hw₀ := (weight_pos (show 0+1 < m by omega)).le
  have hw : ∀ i, i+1 < j → weight m i ≤ weight m (i+1) :=
    fun i hi => weight_step (by omega)
  have h := weighted_nonneg j (weight m) (edgeRate m f u v) hw₀ hw (suffix_nonneg f S hjm hf)
  refine h.trans_eq (sum_congr rfl ?_)
  intro i hi
  have hmi : i+1 < m := by have := mem_range.mp hi; omega
  unfold edgeRate rate
  rw [mul_div_cancel₀ _ (weight_pos hmi).ne']

#print axioms weighted_nonneg
#print axioms suffix_nonneg
#print axioms half_nonneg
end Inner
end Balanced
