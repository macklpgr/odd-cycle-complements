import RigidityExchange
import Lower

/-!
# A quantitative far estimate and equality in a nonnegative split

Controlling changes of the imbalance avoids a case split by the shorter
of the two parts of an edge.
-/
open Finset
noncomputable section
namespace Balanced.Rigid

section Metric
variable {X : Type*} [PseudoMetricSpace X]

theorem edge_length (x y u v : X) (a b β : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a*b*dist x y ≤ edgeGain x y u v a b β +
      (1+β)*(a*b*|(dist y u - dist x u) - (dist y v - dist x v)|) := by
  have hu := dist_triangle x y u
  have hv := dist_triangle y x v
  rw [dist_comm y x] at hv
  dsimp only [edgeGain]
  linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg a),
    mul_le_mul_of_nonneg_left hv (sq_nonneg b),
    mul_le_mul_of_nonneg_left (neg_le_abs ((dist y u-dist x u)-(dist y v-dist x v)))
      (mul_nonneg ha hb)]

def weighted (n : ℕ) (f : ℕ → X) : ℝ :=
  ∑ i ∈ range n, ((i:ℝ)+1)*((n:ℝ)-i)*edge f i

theorem weighted_nonneg (n : ℕ) (f : ℕ → X) : 0 ≤ weighted n f := by
  apply sum_nonneg
  intro i hi
  have h : (i:ℝ) < n := Nat.cast_lt.mpr (mem_range.mp hi)
  exact mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr h.le)) dist_nonneg

theorem weighted_lower (n : ℕ) (f : ℕ → X) (u v : X) :
    weighted n f ≤ lowerSum (n+1) f u v +
      (1+beta (n+1))*weighted n (imbalance f u v) := by
  unfold weighted lowerSum
  rw [Nat.add_sub_cancel, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have h : (i:ℝ) < n := Nat.cast_lt.mpr (mem_range.mp hi)
  rw [imbalance_edge, Nat.cast_succ, add_sub_add_right_eq_sub]
  exact edge_length _ _ _ _ _ _ _ (by positivity) (sub_nonneg.mpr h.le)

theorem far_bound (n : ℕ) (f : ℕ → X) (u v : X) :
    beta (n+1)*weighted n f ≤
      (1+beta (n+1))*common (n+1) f u v - lowerSum (n+1) f u v := by
  have hb := beta_nonneg (n+1) (by omega)
  have he : lowerSum (n+1) f u v + beta (n+1)*weighted n (imbalance f u v) ≤
      common (n+1) f u v := by
    rw [lowerSum_eq, common, Nat.add_sub_cancel, Nat.cast_succ]
    unfold weighted
    linarith only [pairs_le_edges n f]
  linarith only [mul_le_mul_of_nonneg_left (weighted_lower n f u v) hb,
    mul_le_mul_of_nonneg_left he (add_nonneg zero_le_one hb)]

end Metric

theorem far_zero {X : Type*} [MetricSpace X] (m : ℕ) (hm : 2 ≤ m) (f : ℕ → X) (u v : X)
    (hl : 0 ≤ lowerSum m f u v) (hc : common m f u v ≤ 0) : ∀ i < m, f i = f 0 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  have hb : 0 < beta (n+1) :=
    div_pos (sub_pos.mpr (by exact_mod_cast hm : (1:ℝ) < (n+1:ℕ))) (by positivity)
  have hw : weighted n f ≤ 0 := by
    apply le_of_mul_le_mul_left _ hb
    rw [mul_zero]
    exact (far_bound n f u v).trans
      (sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos (by positivity) hc).trans hl))
  have he (i : ℕ) (hi : i < n) : f i = f (i+1) := by
    have hs := single_le_sum (s := range n)
      (f := fun j : ℕ => ((j:ℝ)+1)*((n:ℝ)-j)*edge f j) (fun j hj => mul_nonneg
        (mul_nonneg (by positivity) (sub_nonneg.mpr (Nat.cast_le.mpr (mem_range.mp hj).le)))
          dist_nonneg) (mem_range.mpr hi)
    have hp : 0 < ((i:ℝ)+1)*((n:ℝ)-i) :=
      mul_pos (by positivity) (sub_pos.mpr (Nat.cast_lt.mpr hi))
    apply dist_eq_zero.mp
    apply le_antisymm _ dist_nonneg
    apply le_of_mul_le_mul_left _ hp
    rw [mul_zero]
    exact hs.trans hw
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih => exact (he i (by omega)).symm.trans (ih (by omega))

/-- A split with nonnegative total gain and two nonpositive scores consists
of two constant m-blocks and a singleton, up to cyclic reindexing. -/
theorem rigid_split {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m : ℕ) (hm : 2 ≤ m) (f q : ℕ → E)
    (hl : 0 ≤ lowerSum m f (q 0) (q m))
    (hu : score m f q (q 0) ≤ 0) (hv : score m f q (q m) ≤ 0) :
    (∀ i < m, f i = f 0) ∧ ((∀ i < m, q i = q 0) ∨ (∀ i < m, q (i+1) = q m)) := by
  have he := hl.trans (lowerSum_le_energy m f (q 0) (q m))
  have hz := all_zero m (by omega) f q hu hv he
  obtain ⟨hc,hq⟩ := cap_structure m hm f q hz
  have hs := (energy_le_max m (by omega) f q).trans (max_le hu hv)
  rw [energy, hc, mul_zero, sub_zero] at hs
  exact ⟨far_zero m hm f _ _ hl hs, hq⟩

#print axioms far_bound
#print axioms rigid_split
end Balanced.Rigid
