import SingleAngle

/-! # Exact energy when the first m−1 far vertices coincide -/
open Finset
noncomputable section
namespace Balanced.Single
variable {E : Type*} [MetricSpace E]

private theorem spike_length (n : ℕ) (hn : 0 < n) (f : ℕ → E) (x y : E)
    (hx : ∀ i, i < n → f i=x) (hy : f n=y) :
    along n f = dist x y := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h : ∑ i ∈ range k, edge f i = 0 := by
    refine sum_eq_zero fun i hi => ?_
    have hi' := mem_range.mp hi
    rw [edge,hx i (by omega),hx (i+1) (by omega),dist_self]
  rw [along,sum_range_succ,h,zero_add,edge,hx k (by omega),hy]

private theorem spike_radial (n : ℕ) (f : ℕ → E) (x z : E)
    (hx : ∀ i, i < n → f i=x) : radial n f z = n*dist x z := by
  have h := sum_congr (rfl : range n = range n)
    (fun i hi => congrArg (fun w => dist w z) (hx i (mem_range.mp hi)))
  simpa only [radial,sum_const,card_range,nsmul_eq_mul] using h

private theorem spike_pairs (n : ℕ) (f : ℕ → E) (x y : E)
    (hx : ∀ i, i < n → f i=x) (hy : f n=y) :
    pairs (n+1) f = n*dist x y := by
  have h : pairs n f = 0 := by
    refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => ?_
    rw [hx i (mem_range.mp hi),hx j ((mem_range.mp hj).trans (mem_range.mp hi)),dist_self]
  rw [pairs_extend,h,zero_add,hy,spike_radial n f x y hx]

private theorem spike_cross (n : ℕ) (f : ℕ → E) (x y u v : E)
    (hx : ∀ i, i < n → f i=x) (hy : f n=y)
    (h₀ : dist y u = dist y v) (h₁ : dist x v < dist x u) :
    crossingSum (n+1) (imbalance f u v) = n*(dist x u-dist x v) := by
  let g := imbalance f u v
  have hg (i : ℕ) (hi : i < n) : g i = dist x u-dist x v := by
    unfold g imbalance toPoint
    rw [hx i hi]
  have hn : g n = 0 := by simp [g,imbalance,toPoint,hy,h₀]
  have h : 0 < dist x u-dist x v := sub_pos.mpr h₁
  have hs : ∑ i ∈ range n, ∑ j ∈ range (n+1), cross (g i) (g j) = 0 := by
    refine sum_eq_zero fun i hi => sum_eq_zero fun j _ => ?_
    rw [hg i (mem_range.mp hi),cross,if_neg (fun he => h.not_ge he.1)]
  have ht : ∑ j ∈ range n, cross (g n) (g j) = ∑ _j ∈ range n, (dist x u-dist x v) := by
    refine sum_congr rfl fun j hj => ?_
    rw [hn,hg j (mem_range.mp hj),cross,if_pos ⟨le_rfl,h⟩,sub_zero]
  change ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), cross (g i) (g j) = _
  rw [sum_range_succ,hs,zero_add,sum_range_succ,ht,hn]
  simp [cross,mul_sub]

theorem spike_energy (n : ℕ) (hn : 0 < n) (f : ℕ → E) (x y u v : E)
    (hx : ∀ i, i < n → f i=x) (hy : f n=y)
    (h₀ : dist y u = dist y v) (h₁ : dist x v < dist x u) :
    energy (n+1) f u v = C n 1 * dist x y +
      A n 1 (beta (n+1)) * (dist y u-dist x u) -
      B n 1 (beta (n+1)) * (dist y v-dist x v) := by
  have hr (z : E) : radial (n+1) f z = n*dist x z + dist y z := by
    change (∑ i ∈ range (n+1), dist (f i) z) = _
    rw [sum_range_succ,hy]
    exact congrArg (fun r => r+dist y z) (spike_radial n f x z hx)
  rw [energy,common,Nat.add_sub_cancel,spike_cross n f x y u v hx hy h₀ h₁,
    spike_length n hn f x y hx hy,spike_pairs n f x y hx hy,hr,hr,hy,hx 0 hn,h₀,Nat.cast_succ]
  unfold A B C
  ring

#print axioms spike_energy
end Balanced.Single
