import Triple

/-!
# Counting cyclic intervals

Every pair of indices at separation s lies together in (k−s)₊ windows of
length k≤m on the (2m+1)-cycle. All identities include zero-length windows.
-/
open Finset
open scoped Fin.NatCast
noncomputable section
namespace OddCycle

variable {n m k : ℕ}

theorem sep_le (hn : n = 2*m+1) (i j : Fin n) : sep i j ≤ m := by
  unfold sep
  simp only [fin_diff]
  split_ifs <;> omega

variable [NeZero n]

theorem sum_all {G : Type*} [AddCommMonoid G] (f : Fin n → G) :
    ∑ i, f i = ∑ i ∈ range n, f (i : Fin n) := by
  simpa only [Fin.cast_val_eq_self] using Fin.sum_univ_eq_sum_range (fun j => f (j : Fin n)) n

theorem sum_first {G : Type*} [AddCommMonoid G] (hk : k ≤ n) (f : Fin n → G) :
    (∑ i : Fin n, if i.val < k then f i else 0) = ∑ i ∈ range k, f (i : Fin n) := by
  rw [sum_all]
  calc
    _ = ∑ i ∈ range n, if i < k then f (i : Fin n) else 0 := by
      refine sum_congr rfl fun i hi => ?_
      rw [Fin.val_cast_of_lt (mem_range.mp hi)]
    _ = _ := by
      rw [← sum_filter]
      have e : (range n).filter (fun i => i < k) = range k := by
        ext i
        simp only [mem_filter, mem_range]
        omega
      rw [e]

def win (a : Fin n) (k : ℕ) : Finset (Fin n) :=
  univ.filter (fun i => (i-a).val < k)

omit [NeZero n] in
theorem mem_win (a i : Fin n) (k : ℕ) : i ∈ win a k ↔ (i-a).val < k := by
  simp [win]

theorem win_sum {G : Type*} [AddCommMonoid G] (a : Fin n) (hk : k ≤ n) (f : Fin n → G) :
    ∑ i ∈ win a k, f i = ∑ j ∈ range k, f (a + (j:Fin n)) := by
  rw [win, sum_filter, ← Equiv.sum_comp (Equiv.addLeft a), ← sum_first hk (fun i => f (a+i))]
  simp only [Equiv.coe_addLeft,add_sub_cancel_left]

theorem win_count_ordered (hn : n = 2*m+1) (hk : k ≤ m) (i j : Fin n)
    (hij : (j-i).val = sep i j) :
    (∑ a : Fin n, if i ∈ win a k ∧ j ∈ win a k then (1:ℝ) else 0) =
      ((k - sep i j : ℕ):ℝ) := by
  rw [← Equiv.sum_comp (Equiv.subLeft i)]
  have hh := sep_le hn i j
  have e (b : Fin n) : i ∈ win ((Equiv.subLeft i) b) k ∧ j ∈ win ((Equiv.subLeft i) b) k ↔
      b.val < k - sep i j := by
    rw [mem_win,mem_win]
    change (i-(i-b)).val < k ∧ (j-(i-b)).val < k ↔ _
    rw [sub_sub_cancel,show j-(i-b) = (j-i)+b by abel]
    by_cases hb : b.val < k
    · rw [Fin.val_add, Nat.mod_eq_of_lt (by omega)]
      omega
    · omega
  simp_rw [e]
  rw [sum_first (show k-sep i j ≤ n by omega) (fun _ => (1:ℝ))]
  simp

theorem win_count (hn : n = 2*m+1) (hk : k ≤ m) (i j : Fin n) :
    (∑ a : Fin n, if i ∈ win a k ∧ j ∈ win a k then (1:ℝ) else 0) =
      ((k - sep i j : ℕ):ℝ) := by
  rcases le_total (j-i).val (i-j).val with h|h
  · exact win_count_ordered hn hk i j (min_eq_left h).symm
  · simp_rw [and_comm (a := i ∈ win _ k),sep_comm i j]
    exact win_count_ordered hn hk j i (min_eq_left h).symm

theorem sum_index (m : ℕ) : ∑ k ∈ range (m+1), (k:ℝ) = (m:ℝ)*(m+1)/2 := by
  induction m with
  | zero => norm_num
  | succ m ih => rw [sum_range_succ, ih, Nat.cast_succ]; ring

theorem sum_truncated (s m : ℕ) (hs : s ≤ m) :
    ∑ k ∈ range (m+1), ((k-s : ℕ):ℝ) = ((m:ℝ)-s)*((m:ℝ)+1-s)/2 := by
  rw [show m+1 = s + ((m-s)+1) by omega, sum_range_add]
  have z : ∑ k ∈ range s, ((k-s : ℕ):ℝ) = 0 := by
    refine sum_eq_zero fun k hk => ?_
    rw [Nat.sub_eq_zero_of_le (mem_range.mp hk).le, Nat.cast_zero]
  simp only [z,zero_add,Nat.add_sub_cancel_left,sum_index,Nat.cast_sub hs]
  ring

theorem win_pair_sum (hn : n = 2*m+1) (hk : k ≤ m) (w : Fin n → Fin n → ℝ) :
    ∑ a, ∑ i ∈ win a k, ∑ j ∈ win a k, w i j =
      ∑ i, ∑ j, ((k - sep i j : ℕ):ℝ) * w i j := by
  have e (a : Fin n) : ∑ i ∈ win a k, ∑ j ∈ win a k, w i j =
      ∑ i, ∑ j, (if i ∈ win a k ∧ j ∈ win a k then (1:ℝ) else 0) * w i j := by
    simp only [win, sum_filter, mem_filter, mem_univ,true_and]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : (i-a).val < k <;> simp [h, ite_mul]
  simp_rw [e]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_mul, win_count hn hk]

theorem window_moment (hn : n = 2*m+1) (w : Fin n → Fin n → ℝ) :
    ∑ k ∈ range (m+1), ∑ a, ∑ i ∈ win a k, ∑ j ∈ win a k, w i j =
      ∑ i, ∑ j, (gap i j ^ 2 - 1/4) / 2 * w i j := by
  calc
    _ = ∑ k ∈ range (m+1), ∑ i, ∑ j, ((k - sep i j : ℕ):ℝ) * w i j :=
      sum_congr rfl fun k hk => win_pair_sum hn (Nat.le_of_lt_succ (mem_range.mp hk)) w
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [← sum_mul,sum_truncated _ _ (sep_le hn i j)]
      have hnr : (n:ℝ) = 2*(m:ℝ)+1 := by exact_mod_cast hn
      unfold gap
      rw [hnr]
      ring

#print axioms window_moment
end OddCycle
