import Windows

/-!
# Routing on the odd cycle

The forward arcs of length 0,…,m count every unordered pair exactly once,
with the trivial arcs making zero contribution to the sum of chords.
-/
open Finset
open scoped Fin.NatCast
noncomputable section
namespace OddCycle
variable {n m k : ℕ} [NeZero n]
variable {E : Type*} [PseudoMetricSpace E]

def arc (p : Fin n → E) (i : Fin n) (k : ℕ) : ℝ := ∑ j ∈ win i k, length p j

def chord (p : Fin n → E) (i : Fin n) (k : ℕ) : ℝ :=
  dist (p i) (p (i+(k : Fin n)))

theorem arc_as_path (p : Fin n → E) (i : Fin n) (hk : k ≤ n) :
    arc p i k = Balanced.along k (walk p i) := by
  rw [arc,win_sum _ hk]
  simp only [Balanced.along,Balanced.edge,walk,length,Nat.cast_succ,add_assoc]

theorem path_triangle (q : ℕ → E) (k : ℕ) : dist (q 0) (q k) ≤ Balanced.along k q := by
  induction k with
  | zero => simp [Balanced.along]
  | succ k ih =>
    rw [Balanced.along,sum_range_succ]
    exact (dist_triangle _ (q k) _).trans (add_le_add_right ih _)

theorem chord_le_arc (p : Fin n → E) (i : Fin n) (hk : k ≤ n) :
    chord p i k ≤ arc p i k := by
  rw [arc_as_path p i hk]
  simpa only [walk,Nat.cast_zero,add_zero] using path_triangle (walk p i) k

theorem arc_all (p : Fin n → E) (i : Fin n) : arc p i n = perimeter p := by
  rw [arc,win_sum _ le_rfl,perimeter,← sum_all (fun j => length p (i+j))]
  exact Equiv.sum_comp (Equiv.addLeft i) (length p)

theorem arc_complement (p : Fin n → E) (i : Fin n) (hk : k ≤ n) :
    arc p i k + arc p (i+(k:Fin n)) (n-k) = perimeter p := by
  rw [← arc_all p i,arc,arc,arc,win_sum _ hk,win_sum _ (Nat.sub_le n k),win_sum _ le_rfl]
  have he := sum_range_add (fun j => length p (i+(j:Fin n))) k (n-k)
  rw [Nat.add_sub_of_le hk] at he
  simpa only [Nat.cast_add,add_assoc] using he.symm

theorem arc_plus_chord (p : Fin n → E) (i : Fin n) (hk : k ≤ n) :
    arc p i k + chord p i k ≤ perimeter p := by
  have ht := chord_le_arc p (i+(k:Fin n)) (Nat.sub_le n k)
  rw [chord, add_assoc, ← Nat.cast_add, Nat.add_sub_of_le hk, Fin.natCast_self, add_zero] at ht
  rw [← arc_complement p i hk, chord, dist_comm]
  exact add_le_add_left ht _

theorem sum_arc (p : Fin n → E) (hk : k ≤ n) :
    ∑ i, arc p i k = (k:ℝ) * perimeter p := by
  simp_rw [arc,win_sum _ hk]
  rw [sum_comm]
  have he (j : ℕ) : ∑ i, length p (i+(j:Fin n)) = perimeter p :=
    Equiv.sum_comp (Equiv.addRight (j:Fin n)) (length p)
  simp only [he, sum_const,card_range,nsmul_eq_mul]

theorem sum_chord_reverse (p : Fin n → E) (hk : k ≤ n) :
    ∑ i, chord p i (n-k) = ∑ i, chord p i k := by
  rw [← Equiv.sum_comp (Equiv.addRight (k:Fin n)) (fun i => chord p i (n-k))]
  refine sum_congr rfl fun i _ => ?_
  rw [Equiv.coe_addRight,chord,add_assoc,← Nat.cast_add,Nat.add_sub_of_le hk,Fin.natCast_self,add_zero,dist_comm]
  rfl

theorem sum_all_chords (p : Fin n → E) :
    ∑ k ∈ range n, ∑ i, chord p i k = 2 * total p := by
  rw [sum_comm,total,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  apply sum_congr rfl
  intro i _
  unfold chord
  rw [← sum_all (fun j => dist (p i) (p (i+j)))]
  exact Equiv.sum_comp (Equiv.addLeft i) (fun j => dist (p i) (p j))

theorem sum_short_chords (hn : n = 2*m+1) (p : Fin n → E) :
    ∑ k ∈ range (m+1), ∑ i, chord p i k = total p := by
  let F := fun k => ∑ i, chord p i k
  have z : F 0 = 0 := by simp [F,chord]
  have hfull : ∑ k ∈ range n, F k = 2 * total p := sum_all_chords p
  have e : ∑ j ∈ range m, F (m+1+j) = ∑ j ∈ range m, F (j+1) := by
    rw [← sum_range_reflect (fun j => F (j+1)) m]
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    rw [show m+1+j = n - (m-1-j+1) by omega]
    exact sum_chord_reverse p (by omega)
  have hs := sum_range_add F (m+1) m
  rw [show m+1+m = n by omega,e,hfull] at hs
  change ∑ k ∈ range (m+1), F k = total p
  linarith only [hs,sum_range_succ' F m,z]

theorem total_deficit (hn : n = 2*m+1) (p : Fin n → E) :
    ∑ k ∈ range (m+1), ∑ i, (arc p i k - chord p i k) =
      (m:ℝ)*(m+1)/2 * perimeter p - total p := by
  simp only [sum_sub_distrib,sum_short_chords hn p]
  congr 1
  rw [← sum_index, sum_mul]
  exact sum_congr rfl fun k hk => sum_arc p (by have := mem_range.mp hk; omega)

theorem hard_pos (hn : n = 2*m+1) (hm : 2 ≤ m) (p : Fin n → E)
    (hh : Hard m p) : 0 < perimeter p := by
  have hs : 0 ≤ perimeter p := sum_nonneg fun i _ => dist_nonneg
  rcases hs.eq_or_lt with h|h
  · have hD : 0 ≤ (m:ℝ)*(m+1)/2 * perimeter p - total p := by
      rw [← total_deficit hn]
      exact sum_nonneg fun k hk => sum_nonneg fun i _ =>
        sub_nonneg.mpr (chord_le_arc p i (by have := mem_range.mp hk; omega))
    rw [← h,mul_zero,zero_sub] at hD
    unfold Hard at hh
    rw [← h,mul_zero] at hh
    have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
    exact False.elim (hh.not_ge (mul_nonpos_of_nonneg_of_nonpos (by linarith only [hm'])
      (by linarith only [hD])))
  · exact h

#print axioms total_deficit
end OddCycle
