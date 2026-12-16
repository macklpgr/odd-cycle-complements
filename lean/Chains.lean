import AngleBound

/-!
# Finite paths, unordered pairs and summation by parts

Only the initial segment of a map ℕ → X is used. Functions on a finite list are
read by extending the list arbitrarily past its last entry. Multiplicity is indexed.
-/
open Finset
noncomputable section
namespace Balanced

/-- Discrete forward difference. -/
def change (h : ℕ → ℝ) (i : ℕ) : ℝ := h (i+1) - h i

theorem right_sum (n : ℕ) (h : ℕ → ℝ) :
    ∑ i ∈ range n, (i:ℝ) * change h i =
    (n:ℝ) * h n - ∑ i ∈ range n, h (i+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, ih, Nat.cast_succ, change]
    ring

theorem left_sum (n : ℕ) (h : ℕ → ℝ) :
    ∑ i ∈ range n, ((n:ℝ)-i) * change h i =
    (∑ i ∈ range n, h (i+1)) - (n:ℝ) * h 0 := by
  simp_rw [sub_mul]
  rw [sum_sub_distrib, ← mul_sum, right_sum]
  have ht : ∑ i ∈ range n, change h i = h n - h 0 := sum_range_sub h n
  rw [ht]
  ring

theorem end_sum (n : ℕ) (h : ℕ → ℝ) :
    ∑ i ∈ range n, ((i:ℝ)+1) * change h i =
    ((n:ℝ)+1) * h n - ∑ i ∈ range (n+1), h i := by
  simp_rw [add_mul, one_mul]
  rw [sum_add_distrib, right_sum, sum_range_succ' h]
  have ht : ∑ i ∈ range n, change h i = h n - h 0 := sum_range_sub h n
  rw [ht]
  ring

theorem start_sum (n : ℕ) (h : ℕ → ℝ) :
    ∑ i ∈ range n, ((n:ℝ)-i) * change h i =
    (∑ i ∈ range (n+1), h i) - ((n:ℝ)+1) * h 0 := by
  rw [left_sum, sum_range_succ' h]
  ring

section Metric
variable {X : Type*} [PseudoMetricSpace X]

/-- Edge i runs from vertex i to vertex i+1. -/
def edge (p : ℕ → X) (i : ℕ) : ℝ := dist (p i) (p (i+1))

/-- Length of n edges, including n+1 vertices. -/
def along (n : ℕ) (p : ℕ → X) : ℝ := ∑ i ∈ range n, edge p i

/-- Sum of all unordered distances on n indexed vertices. -/
def pairs (n : ℕ) (p : ℕ → X) : ℝ :=
  ∑ j ∈ range n, ∑ i ∈ range j, dist (p i) (p j)

/-- Distances from the n indexed vertices to z. -/
def radial (n : ℕ) (p : ℕ → X) (z : X) : ℝ :=
  ∑ i ∈ range n, dist (p i) z

/-- Restrict to the tail of a path. -/
def tailPath (p : ℕ → X) (i : ℕ) : X := p (i+1)

/-- Reverse the n-edge path. -/
def flipPath (n : ℕ) (p : ℕ → X) (i : ℕ) : X := p (n-i)

theorem pairs_extend (n : ℕ) (p : ℕ → X) :
    pairs (n+1) p = pairs n p + radial n p (p n) :=
  sum_range_succ (fun j => ∑ i ∈ range j, dist (p i) (p j)) n

theorem radial_tail (n : ℕ) (p : ℕ → X) (z : X) :
    radial (n+1) p z = radial n (tailPath p) z + dist (p 0) z :=
  sum_range_succ' (fun i => dist (p i) z) n

theorem pairs_tail (n : ℕ) (p : ℕ → X) :
    pairs (n+1) p = pairs n (tailPath p) + radial n (tailPath p) (p 0) := by
  induction n with
  | zero => simp [pairs, radial]
  | succ n ih =>
    rw [pairs_extend, ih, radial_tail, pairs_extend n (tailPath p)]
    have hz : radial (n+1) (tailPath p) (p 0) =
        radial n (tailPath p) (p 0) + dist (p (n+1)) (p 0) :=
      sum_range_succ (fun i => dist (p (i+1)) (p 0)) n
    rw [hz, dist_comm (p 0) (p (n+1))]
    unfold tailPath
    ring

theorem radial_flip (n : ℕ) (p : ℕ → X) (z : X) :
    radial (n+1) (flipPath n p) z = radial (n+1) p z := by
  simpa only [radial, flipPath, Nat.add_sub_cancel] using
    sum_range_reflect (fun i => dist (p i) z) (n+1)

theorem pairs_double (n : ℕ) (p : ℕ → X) :
    2 * pairs n p = ∑ j ∈ range n, radial n p (p j) := by
  induction n with
  | zero => simp [pairs]
  | succ n ih =>
    have hz : ∀ j, radial (n+1) p (p j) = radial n p (p j) + dist (p j) (p n) := by
      intro j
      rw [dist_comm (p j) (p n)]
      exact sum_range_succ (fun i => dist (p i) (p j)) n
    rw [pairs_extend, mul_add, ih, sum_range_succ]
    simp_rw [hz, dist_self, add_zero, sum_add_distrib]
    unfold radial
    ring

theorem pairs_flip (n : ℕ) (p : ℕ → X) :
    pairs (n+1) (flipPath n p) = pairs (n+1) p := by
  have h := sum_range_reflect (fun i => radial (n+1) p (p i)) (n+1)
  simp only [Nat.add_sub_cancel] at h
  have h' := pairs_double (n+1) (flipPath n p)
  simp_rw [radial_flip, flipPath] at h'
  linarith only [h', h, pairs_double (n+1) p]

theorem along_flip (n : ℕ) (p : ℕ → X) :
    along n (flipPath n p) = along n p := by
  unfold along
  rw [← sum_range_reflect (edge p) n]
  refine sum_congr rfl ?_
  intro i hi
  have hi' := mem_range.mp hi
  rw [edge, edge, flipPath, flipPath, dist_comm]
  rw [show n-(i+1) = n-1-i by omega, show n-1-i+1 = n-i by omega]

theorem radial_end_le (n : ℕ) (p : ℕ → X) :
    radial n p (p n) ≤ ∑ i ∈ range n, ((i:ℝ)+1) * edge p i := by
  induction n with
  | zero => simp [radial]
  | succ n ih =>
    have h := sum_le_sum (s := range (n+1)) (fun i _ => dist_triangle (p i) (p n) (p (n+1)))
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, Nat.cast_succ,
      sum_range_succ (fun i => dist (p i) (p n)), dist_self, add_zero] at h
    rw [sum_range_succ]
    exact h.trans (add_le_add_right ih _)

theorem pairs_le_edges (n : ℕ) (p : ℕ → X) :
    pairs (n+1) p ≤
    ∑ i ∈ range n, ((i:ℝ)+1) * ((n:ℝ)-i) * edge p i := by
  induction n with
  | zero => simp [pairs]
  | succ n ih =>
    rw [pairs_extend, sum_range_succ]
    have hr := radial_end_le (n+1) p
    rw [sum_range_succ] at hr
    have h : (∑ i ∈ range n, ((i:ℝ)+1) * ((n+1:ℕ)- (i:ℝ)) * edge p i) =
        (∑ i ∈ range n, ((i:ℝ)+1) * ((n:ℝ)-i) * edge p i) +
        ∑ i ∈ range n, ((i:ℝ)+1) * edge p i := by
      rw [← sum_add_distrib]
      refine sum_congr rfl (fun i _ => ?_)
      rw [Nat.cast_succ]
      ring
    rw [h, Nat.cast_succ]
    linarith only [ih,hr]

theorem pairs_tail_le_edges (n : ℕ) (p : ℕ → X) :
    pairs n (tailPath p) ≤ ∑ i ∈ range n, (i:ℝ) * ((n:ℝ)-i) * edge p i := by
  cases n with
  | zero => simp [pairs]
  | succ n =>
    rw [sum_range_succ', Nat.cast_zero, zero_mul, zero_mul, add_zero]
    refine (pairs_le_edges n (tailPath p)).trans_eq ?_
    refine sum_congr rfl (fun i _ => ?_)
    rw [Nat.cast_succ, Nat.cast_succ]
    change ((i:ℝ)+1) * ((n:ℝ)-i) * edge p (i+1) = _
    ring

end Metric
end Balanced
