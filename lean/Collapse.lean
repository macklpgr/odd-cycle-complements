import CapEdge

/-!
# Collapsing all far vertices to a single point

The comparison with the original polygon and reversal are algebraic identities.
The one-point positivity theorem uses the finite clipped-distance bound.
-/
open Finset
noncomputable section
namespace Balanced

section Metric
variable {X : Type*} [PseudoMetricSpace X]

@[simp] theorem along_const (n : ℕ) (x : X) : along n (fun _ => x) = 0 := by
  simp [along, edge]

@[simp] theorem pairs_const (n : ℕ) (x : X) : pairs n (fun _ => x) = 0 := by
  simp [pairs]

@[simp] theorem radial_const (n : ℕ) (x z : X) :
    radial n (fun _ => x) z = (n:ℝ) * dist x z := by
  simp [radial]

theorem collapsed_explicit (m : ℕ) (q : ℕ → X) (x z : X) :
    collapsed m q x z =
    (m:ℝ)^2 * (dist x (q 0) + along m q + dist x (q m)) -
      (pairs (m+1) q + (m:ℝ) * radial (m+1) q x) -
      ((m:ℝ)-1) * ((m:ℝ) * dist x z + radial (m+1) q z) := by
  simp [collapsed, score, perimeter, totalPairs, rowSum]

theorem collapsed_flip (m : ℕ) (q : ℕ → X) (x z : X) :
    collapsed m (flipPath m q) x z = collapsed m q x z := by
  rw [collapsed_explicit, collapsed_explicit, along_flip, pairs_flip, radial_flip, radial_flip]
  simp only [flipPath, Nat.sub_zero, Nat.sub_self]
  ring

theorem collapsed_start (m : ℕ) (q : ℕ → X) (x : X) :
    collapsed m q x (q 0) =
    (m:ℝ)^2 * (along m q + dist (q m) x) -
      (pairs m (tailPath q) + (m:ℝ) *
        (radial m (tailPath q) (q 0) + radial m (tailPath q) x)) := by
  rw [collapsed_explicit, pairs_tail, radial_tail, radial_tail, dist_self,
    dist_comm x (q 0), dist_comm x (q m)]
  ring

theorem collapse_average (m : ℕ) (f q : ℕ → X) (z : X) :
    ∑ i ∈ range m, collapsed m q (f i) z =
      (m:ℝ) * (score m f q z - common m f (q 0) (q m)) := by
  simp only [collapsed_explicit, sum_sub_distrib, sum_add_distrib, ← mul_sum,
    sum_const, card_range, nsmul_eq_mul]
  unfold score perimeter totalPairs rowSum common radial
  ring

theorem collapsed_difference (m : ℕ) (q : ℕ → X) (x y u v : X) :
    (collapsed m q x u - collapsed m q x v) -
    (collapsed m q y u - collapsed m q y v) =
    (m:ℝ) * ((m:ℝ)-1) * ((dist y u - dist y v) - (dist x u - dist x v)) := by
  simp only [collapsed_explicit]
  ring

end Metric

section Inner
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem cap_budget (m : ℕ) (q : ℕ → E) (x : E) (hu : dist (q 0) x ≤ dist (q m) x) :
    pairs m (tailPath q) + (m:ℝ) *
      (radial m (tailPath q) (q 0) + radial m (tailPath q) x) ≤
        (m:ℝ)^2 * (along m q + dist (q m) x) := by
  let A := toPoint q (q 0)
  let B := fun i => clipped x (dist (q m) x) (q i)
  have hs : (∑ i ∈ range m, ((i:ℝ) * ((m:ℝ)-i) * edge q i +
      (m:ℝ) * (((m:ℝ)-i) * change A i - (i:ℝ) * change B i))) ≤
      ∑ i ∈ range m, (m:ℝ)^2 * edge q i := by
    apply sum_le_sum
    intro i hi
    have him : (i:ℝ) ≤ m := Nat.cast_le.mpr (mem_range.mp hi).le
    have h := cap_edge (q 0) x (q i) (q (i+1)) (dist (q m) x)
      ((m:ℝ)-i) i hu (sub_nonneg.mpr him) (Nat.cast_nonneg _)
    rw [sub_add_cancel] at h
    dsimp [A, B, toPoint, change, edge]
    linarith only [h]
  rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, left_sum, right_sum, ← mul_sum] at hs
  have h₀ : A 0 = 0 := dist_self _
  have hm : B m = dist (q m) x := max_self _
  have ht : (∑ i ∈ range m, A (i+1)) = radial m (tailPath q) (q 0) := rfl
  have hp : radial m (tailPath q) x ≤ ∑ i ∈ range m, B (i+1) :=
    sum_le_sum fun i _ => le_max_right _ _
  rw [h₀,hm,ht] at hs
  unfold along
  linarith only [hs, pairs_tail_le_edges m q, mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg m)]

theorem collapsed_nearer_start (m : ℕ) (q : ℕ → E) (x : E)
    (hu : dist x (q 0) ≤ dist x (q m)) : 0 ≤ collapsed m q x (q 0) := by
  rw [dist_comm x (q 0), dist_comm x (q m)] at hu
  rw [collapsed_start]
  exact sub_nonneg.mpr (cap_budget m q x hu)

theorem collapsed_nearer_end (m : ℕ) (q : ℕ → E) (x : E)
    (hv : dist x (q m) ≤ dist x (q 0)) : 0 ≤ collapsed m q x (q m) := by
  rw [← collapsed_flip]
  have h := collapsed_nearer_start m (flipPath m q) x
  rw [show flipPath m q 0 = q m by simp [flipPath],
      show flipPath m q m = q 0 by simp [flipPath]] at h
  exact h hv

#print axioms collapse_average
#print axioms collapsed_nearer_start
#print axioms collapsed_nearer_end
end Inner
end Balanced
