import SmallTable
import LastStep
import ThreeStrip
import Strip

/-!
# Projection estimate for short odd polygons

A rightmost peak controls all suffixes through the three-distance inequality.
Each edge is compared directly with the weighted increment. Reversing the
second half swaps the two sites.
-/
open Finset
noncomputable section
namespace Balanced
namespace Short

section Metric
variable {Z : Type*} [PseudoMetricSpace Z]

def comparison (m : ℕ) (u v p q : Z) : ℝ :=
  comparisonC m*dist p q + (dist q u-dist p u) - comparisonB m*(dist q v-dist p v)

theorem comparison_suffix (m j : ℕ) (f : ℕ → Z) (u v : Z)
    (hC : 0 ≤ comparisonC m) (i : ℕ) (hi : i ≤ j) :
    comparison m u v (f i) (f j) ≤ ∑ k ∈ Ico i j, comparison m u v (f k) (f (k+1)) := by
  induction hi using Nat.decreasingInduction with
  | self => simp [comparison]
  | of_succ i hi ih =>
    rw [sum_eq_sum_Ico_succ_bot hi]
    refine le_trans ?_ (add_le_add le_rfl ih)
    unfold comparison
    linarith only [mul_le_mul_of_nonneg_left (dist_triangle (f i) (f (i+1)) (f j)) hC]

end Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m j : ℕ} {f : ℕ → E} {u v : E} {X Y : E →ₗ[ℝ] ℝ} {c d W : ℝ}

def separated (m : ℕ) (z : E) (X Y : E →ₗ[ℝ] ℝ) (c d W : ℝ) : Prop :=
  W + rho m * Real.sqrt ((X z-c)^2 + (W-min (Y z-d) (d+W-Y z))^2) ≤
    Real.sqrt ((X z-c)^2 + (min (Y z-d) (d+W-Y z))^2)

theorem step_lower (data : PeakData m j f u v X Y c d W (smallR m))
    (hR : 1 ≤ smallR m) (highest : ∀ i, i < m → X (f i) ≤ X (f j))
    (a : E) (hax : X a ≤ c) (ha : Y a ∈ Set.Icc d (d+W)) (i : ℕ) (hi : i < j) :
    -(slack m i)*dist (f i) (f (i+1)) ≤ dist (f (i+1)) a-dist (f i) a := by
  have hj := data.peak
  by_cases h : i+2=m
  · have he : i+1=j := by omega
    rw [slack,if_pos h,he]
    let S : Sites.Band E := ⟨X,Y,c,d,W,data.coords,data.width⟩
    exact S.last_step _ _ _ (smallR m) (zero_lt_one.trans_le hR) hax (data.farX i (by omega))
      (highest i (by omega)) ha (data.farY i (by omega)) (data.farY j hj) data.deep
  · rw [slack,if_neg h]
    linarith only [dist_triangle (f i) (f (i+1)) a]

theorem edge_bound (hm : 3 ≤ m) (hm' : m ≤ 7)
    (data : PeakData m j f u v X Y c d W (smallR m))
    (highest : ∀ i, i < m → X (f i) ≤ X (f j)) (i : ℕ) (hi : i < j) :
    K m i * comparison m u v (f i) (f (i+1)) ≤ gain m i u v (f i) (f (i+1)) := by
  have hR := (separation m hm hm').1
  have h := (certificate m i hm hm' (show i+1 < m from Nat.lt_of_le_of_lt hi data.peak)).2.2
  have hu := abs_dist_sub_le (f (i+1)) (f i) u
  have hv := abs_dist_sub_le (f (i+1)) (f i) v
  rw [dist_comm (f (i+1)) (f i)] at hu hv
  exact signed _ _ _ _ _ _ _ _ _ _ h dist_nonneg
    (step_lower data hR highest u data.capU data.vertU i hi) (le_of_abs_le hu)
    (step_lower data hR highest v data.capV data.vertV i hi) (le_of_abs_le hv)

theorem half (hm : 3 ≤ m) (hm' : m ≤ 7)
    (data : PeakData m j f u v X Y c d W (smallR m))
    (hzc : c < X (f j)) (highest : ∀ i, i < m → X (f i) ≤ X (f j))
    (hsep : separated m (f j) X Y c d W) : 0 ≤ halfGain m j f u v := by
  have hj := data.peak
  obtain ⟨hR,hC,hBC,hang⟩ := separation m hm hm'
  have h₀ : 0 ≤ K m 0 := (certificate m 0 hm hm' (by omega)).1
  have hw : ∀ i, i+1 < j → K m i ≤ K m (i+1) :=
    fun i hi => (certificate m i hm hm' (hi.trans hj)).2.1
  have hc : ∀ i, i ≤ j → 0 ≤ ∑ k ∈ Ico i j, comparison m u v (f k) (f (k+1)) := by
    intro i hi
    refine le_trans ?_ (comparison_suffix m j f u v hC i hi)
    have hdiff : comparisonB m - comparisonC m = rho m := by
      unfold comparisonB comparisonC
      ring
    exact three_strip (f j) u v (f i) X Y c d W (smallR m) (comparisonB m) (comparisonC m)
      data.coords data.width hR hC hBC hzc data.deep hang (by rw [hdiff]; exact hsep)
      data.capU data.capV (data.farX i (by omega)) (data.farY j hj) data.vertU data.vertV
      (data.farY i (by omega))
  have hs := weighted_nonneg j (K m) (fun k => comparison m u v (f k) (f (k+1))) h₀ hw hc
  refine hs.trans (sum_le_sum ?_)
  intro i hi
  exact edge_bound hm hm' data highest i (mem_range.mp hi)

end Short

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Any rightmost peak satisfying the two depth inequalities suffices. -/
theorem small_peak (m j : ℕ) (f : ℕ → E) (u v : E) (X Y : E →ₗ[ℝ] ℝ) (c d W : ℝ)
    (hm : 3 ≤ m) (hm' : m ≤ 7) (data : PeakData m j f u v X Y c d W (smallR m))
    (hzc : c < X (f j)) (highest : ∀ i, i < m → X (f i) ≤ X (f j))
    (hsep : W + rho m * Real.sqrt ((X (f j)-c)^2+(W-min (Y (f j)-d) (d+W-Y (f j)))^2) ≤
      Real.sqrt ((X (f j)-c)^2+(min (Y (f j)-d) (d+W-Y (f j)))^2)) :
    0 ≤ lowerSum m f u v := by
  have hj := data.peak
  have he : flipPath (m-1) f (m-1-j) = f j := by
    rw [flipPath,show m-1-(m-1-j) = j by omega]
  have d' : PeakData m (m-1-j) (flipPath (m-1) f) v u X Y c d W (smallR m) :=
    ⟨data.coords,data.width,data.capV,data.capU,
      fun i _ => data.farX (m-1-i) (by omega),data.vertV,data.vertU,
      fun i _ => data.farY (m-1-i) (by omega),by omega,by rw [he]; exact data.deep⟩
  rw [lower_halves m j hj]
  refine add_nonneg (Short.half hm hm' data hzc highest hsep) (Short.half hm hm' d' ?_ ?_ ?_)
  · rw [he]
    exact hzc
  · rw [he]
    exact fun i _ => highest (m-1-i) (by omega)
  · rw [he]
    exact hsep

theorem small_peak_theorem : SmallPeakTheorem E := small_peak

#print axioms Short.half
#print axioms small_peak
#print axioms small_peak_theorem
end Balanced
