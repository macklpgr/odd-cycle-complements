import PeakGain

/-!
# A deep vertex anywhere in the far block suffices

On either oriented half of the block, the weights increase right up to the
chosen vertex, however far that vertex lies from the centre.
-/
open Finset
noncomputable section
namespace Balanced

def peakEdgeRate {X : Type*} [PseudoMetricSpace X]
    (m : ℕ) (f : ℕ → X) (u v : X) (k : ℕ) : ℝ :=
  peakRate m k u v (f k) (f (k+1))

theorem potential_le_suffix {X : Type*} [PseudoMetricSpace X]
    {m j : ℕ} {K r ρ : ℝ} (h : StripBounds m K r ρ) (hρ : ρ ≤ 1/2) (hj : j < m)
    (f : ℕ → X) (u v : X) (i : ℕ) (hi : i ≤ j) :
    potential ρ u v (f j) - potential ρ u v (f i) ≤
      ∑ k ∈ Ico i j, peakEdgeRate m f u v k := by
  induction hi using Nat.decreasingInduction with
  | self => simp
  | of_succ i hi ih =>
    rw [sum_eq_sum_Ico_succ_bot hi]
    have h₀ := potential_le_rate h hρ (show i+1 < m by omega) u v (f i) (f (i+1))
    change _ ≤ peakRate m i u v (f i) (f (i+1)) + _
    linarith only [h₀,ih]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m j : ℕ} {u v : E}

theorem peak_suffix (f : ℕ → E) (S : Strip m u v (f j)) (hρ : S.ρ ≤ 1/2) (hj : j < m)
    (hf : ∀ i, i ≤ j → S.contains (f i)) (i : ℕ) (hi : i ≤ j) :
    0 ≤ ∑ k ∈ Ico i j, peakEdgeRate m f u v k := by
  induction hi using Nat.decreasingInduction with
  | self => simp
  | of_succ i hi ih =>
    have h₀ := hf i hi.le
    have h₁ := hf (i+1) hi
    have hmi : i+1 < m := by omega
    by_cases hx : S.low (f i)
    · exact (S.low_potential _ h₀ hx).trans (potential_le_suffix S.bounds hρ hj f u v i hi.le)
    rw [sum_eq_sum_Ico_succ_bot hi]
    by_cases hy : S.low (f (i+1))
    · obtain ⟨t,ht,he⟩ := S.crossing _ _ hx hy
      let p := onEdge (f i) (f (i+1)) t
      have hp : S.contains p := S.contains_onEdge h₀ h₁ t ht
      have hleft := peakRate_of_sixty hmi u v (f i) p (S.high_edge _ _ h₀ hp hx he.ge)
      have hcut := peakRate_cut hmi u v (f i) (f (i+1)) p (onEdge_dist_add _ _ t ht)
      have hright := S.low_potential p hp he.le
      have hp' := potential_le_rate S.bounds hρ hmi u v p (f (i+1))
      have ht' := potential_le_suffix S.bounds hρ hj f u v (i+1) hi
      change 0 ≤ peakRate m i u v (f i) (f (i+1)) + _
      linarith only [hleft,hcut,hright,hp',ht']
    · have hhigh := S.high_edge _ _ h₀ h₁ hx (le_of_not_ge hy)
      exact add_nonneg (peakRate_of_sixty hmi u v _ _ hhigh) ih

theorem peak_half (f : ℕ → E) (S : Strip m u v (f j)) (hρ : S.ρ ≤ 1/2)
    (hm : 2 ≤ m) (hj : j < m) (hf : ∀ i, i ≤ j → S.contains (f i)) :
    0 ≤ halfGain m j f u v := by
  have hw₀ := (peakWeight_pos (show 0+1 < m by omega)).le
  have hw : ∀ i, i+1 < j → peakWeight m i ≤ peakWeight m (i+1) :=
    fun i hi => peakWeight_step (hi.trans hj)
  have h := weighted_nonneg j (peakWeight m) (peakEdgeRate m f u v) hw₀ hw
    (peak_suffix f S hρ hj hf)
  refine h.trans_eq (sum_congr rfl ?_)
  intro i hi
  have hmi : i+1 < m := by have := mem_range.mp hi; omega
  unfold peakEdgeRate peakRate
  rw [mul_div_cancel₀ _ (peakWeight_pos hmi).ne']

/-- Peak criterion. It includes extreme choices j=0 and j=m−1. -/
theorem peak_theorem : PeakTheorem E := by
  intro m j f u v X Y c d W K r ρ hm data h hρ
  have hj := data.peak
  have hk : m-1-j < m := by omega
  have he : flipPath (m-1) f (m-1-j) = f j := by
    rw [flipPath,show m-1-(m-1-j) = j by omega]
  let S : Strip m u v (f j) :=
    ⟨X,Y,c,d,W,K,r,ρ,data.coords,h,data.width,data.capU,data.capV,
      data.vertU,data.vertV,data.farY j hj,data.deep⟩
  let T : Strip m v u (flipPath (m-1) f (m-1-j)) :=
    ⟨X,Y,c,d,W,K,r,ρ,data.coords,h,data.width,data.capV,data.capU,
      data.vertV,data.vertU,by rw [he]; exact data.farY j hj,by rw [he]; exact data.deep⟩
  rw [lower_halves m j hj]
  apply add_nonneg
  · apply peak_half f S hρ hm hj
    intro i hi
    exact ⟨data.farX i (by omega),data.farY i (by omega)⟩
  · apply peak_half _ T hρ hm hk
    intro i _
    exact ⟨data.farX (m-1-i) (by omega),data.farY (m-1-i) (by omega)⟩

theorem peak_score (m j : ℕ) (f q : ℕ → E) (X Y : E →ₗ[ℝ] ℝ) (c d W K r ρ : ℝ)
    (hm : 2 ≤ m) (data : PeakData m j f (q 0) (q m) X Y c d W K)
    (h : StripBounds m K r ρ) (hρ : ρ ≤ 1/2) :
    0 ≤ lowerSum m f (q 0) (q m) ∧ 0 ≤ energy m f (q 0) (q m) ∧
    0 ≤ max (score m f q (q 0)) (score m f q (q m)) := by
  have h₀ := peak_theorem (E := E) m j f _ _ X Y c d W K r ρ hm data h hρ
  exact ⟨h₀,finite_test m f q hm h₀⟩

#print axioms peak_suffix
#print axioms peak_half
#print axioms peak_theorem
#print axioms peak_score
end Balanced
