import Polygon

/-!
# Discrete lower bound from finite edge differences

Neither convexity nor an angle hypothesis enters this argument.
-/
open Finset
noncomputable section
namespace Balanced

theorem cross_pair (x y : ℝ) : cross x y + cross y x ≤ dist y x := by
  unfold cross
  rw [Real.dist_eq]
  split <;> split
  · rename_i h k
    linarith only [h.1, k.2]
  · simpa only [add_zero] using le_abs_self (y-x)
  · linarith only [neg_le_abs (y-x)]
  · simpa only [add_zero] using abs_nonneg (y-x)

theorem crossing_le_pairs (m : ℕ) (h : ℕ → ℝ) : crossingSum m h ≤ pairs m h := by
  have hs := sum_le_sum (s := range m) fun i _ =>
    sum_le_sum (s := range m) fun j _ => cross_pair (h i) (h j)
  simp only [sum_add_distrib] at hs
  have hr : (∑ i ∈ range m, ∑ j ∈ range m, cross (h j) (h i)) = crossingSum m h := sum_comm
  rw [hr] at hs
  change crossingSum m h + crossingSum m h ≤ ∑ i ∈ range m, radial m h (h i) at hs
  rw [← pairs_double] at hs
  linarith only [hs]

theorem beta_nonneg (m : ℕ) (hm : 0 < m) : 0 ≤ beta m := by
  have h : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  exact div_nonneg (sub_nonneg.mpr h) (Nat.cast_nonneg _)

theorem beta_le_one (m : ℕ) (hm : 0 < m) : beta m ≤ 1 :=
  (div_le_one (Nat.cast_pos.mpr hm : 0 < (m:ℝ))).2 (by linarith)

section Metric
variable {X : Type*} [PseudoMetricSpace X]

theorem imbalance_edge (f : ℕ → X) (u v : X) (i : ℕ) :
    edge (imbalance f u v) i = |change (toPoint f u) i - change (toPoint f v) i| := by
  unfold edge
  rw [dist_comm, Real.dist_eq]
  congr 1
  unfold change imbalance
  ring

theorem edge_decomp (n i : ℕ) (f : ℕ → X) (u v : X) (β : ℝ) :
    edgeGain (f i) (f (i+1)) u v ((i:ℝ)+1) (((n+1:ℕ):ℝ)-(i+1)) β =
    ((n:ℝ)+1)^2 * edge f i - ((i:ℝ)+1)*((n:ℝ)-i)*edge f i +
    ((n:ℝ)+1) * (((i:ℝ)+1)*change (toPoint f u) i - ((n:ℝ)-i)*change (toPoint f v) i) -
    β * (((i:ℝ)+1)*((n:ℝ)-i)*edge (imbalance f u v) i) := by
  rw [imbalance_edge, Nat.cast_succ]
  dsimp only [edgeGain, edge, toPoint, change]
  ring

theorem lowerSum_eq (n : ℕ) (f : ℕ → X) (u v : X) :
    lowerSum (n+1) f u v =
    ((n:ℝ)+1)^2 * (along n f + dist (f n) u + dist (f 0) v) -
    ((n:ℝ)+1)*(radial (n+1) f u + radial (n+1) f v) -
    (∑ i ∈ range n, ((i:ℝ)+1)*((n:ℝ)-i)*edge f i) -
    beta (n+1) * ∑ i ∈ range n, ((i:ℝ)+1)*((n:ℝ)-i)*edge (imbalance f u v) i := by
  unfold lowerSum
  simp only [Nat.add_sub_cancel, edge_decomp, sum_sub_distrib, sum_add_distrib, ← mul_sum,
    end_sum, start_sum]
  unfold along radial toPoint
  ring

theorem lowerSum_le_energy (m : ℕ) (f : ℕ → X) (u v : X) :
    lowerSum m f u v ≤ energy m f u v := by
  cases m with
  | zero => simp [lowerSum, energy, common, beta, pairs]
  | succ n =>
    rw [lowerSum_eq, energy, common, Nat.add_sub_cancel, Nat.cast_succ]
    have hp := pairs_le_edges n f
    have hh := (crossing_le_pairs (n+1) (imbalance f u v)).trans
      (pairs_le_edges n (imbalance f u v))
    exact sub_le_sub (sub_le_sub le_rfl hp)
      (mul_le_mul_of_nonneg_left hh (beta_nonneg _ (Nat.succ_pos _)))

#print axioms lowerSum_eq
#print axioms lowerSum_le_energy
end Metric
end Balanced
