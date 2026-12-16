import FixedScalar
import SmallPeak

/-! # Eight far vertices at the exact depth

The three-site comparison for short chains extends one size further.
Only the final edge can need the stronger one-sided distance estimate.
-/
open Finset
noncomputable section
namespace Balanced.Fixed
open Short

def slackEight (i : ℕ) : ℝ := if i+2=8 then 5/8 else 1

set_option maxHeartbeats 1400000 in
theorem row_eight (i : ℕ) (hi : i+1 < 8) :
    0 ≤ K 8 i ∧ K 8 i ≤ K 8 (i+1) ∧
    both (slackEight i) ((i:ℝ)+1) (8-(i+1)) (K 8 i) (comparisonB 8) (comparisonC 8) (beta 8) := by
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [K,both,budget,cost,slackEight,beta,comparisonB,comparisonC,tau,rho,min_def,max_def]

theorem separation_eight : 0 ≤ comparisonC 8 ∧ comparisonC 8 ≤ comparisonB 8 ∧
    (1+(comparisonB 8)^2-(comparisonC 8)^2)*(4*(8/5)^2+1) ≤
      2*comparisonB 8*(4*(8/5)^2-1) := by
  norm_num [comparisonB,comparisonC,tau,rho]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {j : ℕ} {f : ℕ → E} {u v : E} {X Y : E →ₗ[ℝ] ℝ} {c d W : ℝ}

theorem eight_step (data : PeakData 8 j f u v X Y c d W (8/5))
    (highest : ∀ i, i < 8 → X (f i) ≤ X (f j)) (i : ℕ) (hi : i < j)
    (a : E) (hax : X a ≤ c) (ha : Y a ∈ Set.Icc d (d+W)) :
    -(slackEight i)*dist (f i) (f (i+1)) ≤ dist (f (i+1)) a-dist (f i) a := by
  have hj := data.peak
  by_cases h : i+2=8
  · have he : i+1=j := by omega
    rw [slackEight,if_pos h,he,show (5/8:ℝ) = 1/(8/5) by norm_num]
    let S : Sites.Band E := ⟨X,Y,c,d,W,data.coords,data.width⟩
    exact S.last_step _ _ _ (8/5) (by norm_num) hax (data.farX i (by omega))
      (highest i (by omega)) ha (data.farY i (by omega)) (data.farY j hj) data.deep
  · rw [slackEight,if_neg h]
    linarith only [dist_triangle (f i) (f (i+1)) a]

theorem eight_half (data : PeakData 8 j f u v X Y c d W (8/5))
    (hzc : c < X (f j)) (highest : ∀ i, i < 8 → X (f i) ≤ X (f j))
    (hsep : separated 8 (f j) X Y c d W) : 0 ≤ halfGain 8 j f u v := by
  have hj := data.peak
  obtain ⟨hC,hBC,hang⟩ := separation_eight
  have h₀ := (row_eight 0 (by omega)).1
  have hw : ∀ i, i+1 < j → K 8 i ≤ K 8 (i+1) :=
    fun i hi => (row_eight i (hi.trans hj)).2.1
  have hc : ∀ i, i ≤ j → 0 ≤ ∑ k ∈ Ico i j, comparison 8 u v (f k) (f (k+1)) := by
    intro i hi
    refine le_trans ?_ (comparison_suffix 8 j f u v hC i hi)
    have hdiff : comparisonB 8 - comparisonC 8 = rho 8 := by
      unfold comparisonB comparisonC
      ring
    exact three_strip (f j) u v (f i) X Y c d W (8/5) (comparisonB 8) (comparisonC 8)
      data.coords data.width (by norm_num) hC hBC hzc data.deep hang (by rw [hdiff]; exact hsep)
      data.capU data.capV (data.farX i (by omega)) (data.farY j hj) data.vertU data.vertV
      (data.farY i (by omega))
  have hs := weighted_nonneg j (K 8) (fun k => comparison 8 u v (f k) (f (k+1))) h₀ hw hc
  refine hs.trans (sum_le_sum ?_)
  intro i hi
  have hi' := mem_range.mp hi
  have h := (row_eight i (by omega)).2.2
  have hu := abs_dist_sub_le (f (i+1)) (f i) u
  have hv := abs_dist_sub_le (f (i+1)) (f i) v
  rw [dist_comm (f (i+1)) (f i)] at hu hv
  unfold gain
  rw [Nat.cast_ofNat]
  exact signed _ _ _ _ _ _ _ _ _ _ h dist_nonneg
    (eight_step data highest i hi' u data.capU data.vertU) (le_of_abs_le hu)
    (eight_step data highest i hi' v data.capV data.vertV) (le_of_abs_le hv)

theorem eight (data : PeakData 8 j f u v X Y c d W (8/5))
    (hzc : c < X (f j)) (highest : ∀ i, i < 8 → X (f i) ≤ X (f j))
    (hsep : separated 8 (f j) X Y c d W) : 0 ≤ lowerSum 8 f u v := by
  have hj := data.peak
  have he : flipPath (8-1) f (8-1-j) = f j := by
    rw [flipPath,show 8-1-(8-1-j) = j by omega]
  have d' : PeakData 8 (8-1-j) (flipPath (8-1) f) v u X Y c d W (8/5) :=
    ⟨data.coords,data.width,data.capV,data.capU,
      fun i _ => data.farX (8-1-i) (by omega),data.vertV,data.vertU,
      fun i _ => data.farY (8-1-i) (by omega),by omega,by rw [he]; exact data.deep⟩
  rw [lower_halves 8 j hj]
  refine add_nonneg (eight_half data hzc highest hsep) (eight_half d' ?_ ?_ ?_)
  · rw [he]
    exact hzc
  · rw [he]
    exact fun i _ => highest (8-1-i) (by omega)
  · rw [he]
    exact hsep

#print axioms row_eight
#print axioms eight
end Balanced.Fixed
