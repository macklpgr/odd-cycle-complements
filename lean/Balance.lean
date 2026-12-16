import Collapse

/-!
# Passing from collapsed scores to a fixed endpoint

A symmetrised two-index comparison avoids any division by the sizes of
the tie groups. Either group is allowed to be empty.
-/
open Finset
noncomputable section
namespace Balanced

def selectScore (h u v : ℝ) : ℝ := if h ≤ 0 then u else v

theorem select_exchange (x y ux vx uy vy k : ℝ)
    (hd : (ux-vx) - (uy-vy) = k*(y-x)) :
    selectScore x uy vy + selectScore y ux vx =
      selectScore x ux vx + selectScore y uy vy - k*(cross x y + cross y x) := by
  by_cases hx : x ≤ 0 <;> by_cases hy : y ≤ 0
  · simp [selectScore, cross, hx, hy, not_lt.mpr hx, not_lt.mpr hy, add_comm]
  · simp [selectScore, cross, hx, hy, not_lt.mpr hx, lt_of_not_ge hy]
    linarith only [hd]
  · simp [selectScore, cross, hx, hy, not_lt.mpr hy, lt_of_not_ge hx]
    linarith only [hd]
  · simp [selectScore, cross, hx, hy, add_comm]

theorem exchange_bound (m : ℕ) (h U V : ℕ → ℝ) (k : ℝ)
    (hp : ∀ i ∈ range m, 0 ≤ selectScore (h i) (U i) (V i))
    (hd : ∀ i ∈ range m, ∀ j ∈ range m,
      (U i - V i) - (U j - V j) = k*(h j - h i)) :
    -(k * crossingSum m h) ≤
      ∑ i ∈ range m, ∑ j ∈ range m, selectScore (h i) (U j) (V j) := by
  let Z := fun i j => selectScore (h i) (U j) (V j)
  let W := fun i j => cross (h i) (h j)
  have hpair : ∀ i ∈ range m, ∀ j ∈ range m,
      -(k * (W i j + W j i)) ≤ Z i j + Z j i := by
    intro i hi j hj
    unfold Z W
    rw [select_exchange _ _ _ _ _ _ _ (hd i hi j hj)]
    linarith only [hp i hi, hp j hj]
  have hs := sum_le_sum (s := range m) fun i hi => sum_le_sum (s := range m) (hpair i hi)
  simp only [sum_neg_distrib, ← mul_sum, sum_add_distrib] at hs
  have hW : (∑ i ∈ range m, ∑ j ∈ range m, W j i) = ∑ i ∈ range m, ∑ j ∈ range m, W i j :=
    sum_comm
  have hZ : (∑ i ∈ range m, ∑ j ∈ range m, Z j i) = ∑ i ∈ range m, ∑ j ∈ range m, Z i j :=
    sum_comm
  rw [hW,hZ] at hs
  change -(k * (∑ i ∈ range m, ∑ j ∈ range m, W i j)) ≤
    ∑ i ∈ range m, ∑ j ∈ range m, Z i j
  linarith only [hs]

theorem fixed_endpoint (m : ℕ) (hm : 0 < m) (h U V : ℕ → ℝ) (u v C : ℝ)
    (hp : ∀ i ∈ range m, 0 ≤ selectScore (h i) (U i) (V i))
    (hd : ∀ i ∈ range m, ∀ j ∈ range m,
      (U i - V i) - (U j - V j) = (m:ℝ)*((m:ℝ)-1)*(h j - h i))
    (hu : ∑ i ∈ range m, U i = (m:ℝ) * (u-C))
    (hv : ∑ i ∈ range m, V i = (m:ℝ) * (v-C)) :
    C - beta m * crossingSum m h ≤ max u v := by
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hrow : ∀ i ∈ range m,
      (∑ j ∈ range m, selectScore (h i) (U j) (V j)) ≤ (m:ℝ) * (max u v - C) := by
    intro i _
    by_cases hx : h i ≤ 0
    · simp only [selectScore, if_pos hx, hu]
      exact mul_le_mul_of_nonneg_left (sub_le_sub (le_max_left _ _) le_rfl) hm'.le
    · simp only [selectScore, if_neg hx, hv]
      exact mul_le_mul_of_nonneg_left (sub_le_sub (le_max_right _ _) le_rfl) hm'.le
  have hs := (exchange_bound m h U V _ hp hd).trans (sum_le_sum hrow)
  rw [sum_const, card_range, nsmul_eq_mul] at hs
  have hc : (m:ℝ)^2 * beta m = (m:ℝ)*((m:ℝ)-1) := by
    unfold beta
    field_simp
  apply le_of_mul_le_mul_left _ (pow_pos hm' 2)
  rw [mul_sub, ← mul_assoc, hc]
  linarith only [hs]

/-- Balanced collapse for the exact finite increment, before any angle estimate. -/
theorem energy_le_max {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m : ℕ) (hm : 0 < m) (f q : ℕ → E) :
    energy m f (q 0) (q m) ≤ max (score m f q (q 0)) (score m f q (q m)) := by
  refine fixed_endpoint m hm (imbalance f (q 0) (q m))
    (fun i => collapsed m q (f i) (q 0)) (fun i => collapsed m q (f i) (q m)) _ _ _
    ?_ ?_ (collapse_average m f q (q 0)) (collapse_average m f q (q m))
  · intro i _
    unfold selectScore imbalance toPoint
    split
    · rename_i h
      exact collapsed_nearer_start m q (f i) (sub_nonpos.mp h)
    · rename_i h
      exact collapsed_nearer_end m q (f i) (sub_pos.mp (lt_of_not_ge h)).le
  · intro i _ j _
    exact collapsed_difference m q (f i) (f j) (q 0) (q m)

#print axioms fixed_endpoint
#print axioms energy_le_max
end Balanced
