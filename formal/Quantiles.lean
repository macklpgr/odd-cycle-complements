import Windows
import Mathlib.Data.Fin.Tuple.Sort

/-! # Order statistics of a finite cyclic list, with ties -/
open Finset
open scoped Fin.NatCast
noncomputable section
namespace OddCycle
variable {n m k : ℕ} [NeZero n] (v : Fin n → ℝ)

/-- Order statistics, indexed from zero. Only arguments smaller than n are used. -/
def value (k : ℕ) := v (Tuple.sort v (k : Fin n))
def rankOf (i : Fin n) := ((Tuple.sort v).symm i).val

theorem value_rank (i : Fin n) : value v (rankOf v i) = v i := by
  simp only [value,rankOf,Fin.cast_val_eq_self,Equiv.apply_symm_apply]

omit [NeZero n] in
theorem rank_lt (i : Fin n) : rankOf v i < n := Fin.isLt _

theorem value_mono {a b : ℕ} (hab : a ≤ b) (hb : b < n) : value v a ≤ value v b := by
  apply Tuple.monotone_sort v
  change ((a:Fin n).val) ≤ ((b:Fin n).val)
  rw [Fin.val_cast_of_lt (hab.trans_lt hb),Fin.val_cast_of_lt hb]
  exact hab

theorem value_bounds (i : Fin n) : value v 0 ≤ v i ∧ v i ≤ value v (n-1) := by
  have hi := rank_lt v i
  nth_rw 1 2 [← value_rank v i]
  exact ⟨value_mono v (Nat.zero_le _) hi,value_mono v (by omega) (by omega)⟩

theorem rank_count (hk : k ≤ n) :
    (univ.filter (fun i => rankOf v i < k)).card = k := by
  rw [card_filter,← Equiv.sum_comp (Tuple.sort v)]
  simp only [rankOf,Equiv.symm_apply_apply]
  rw [sum_first hk (fun _ => (1:ℕ))]
  simp

theorem rank_count_ge (hk : k ≤ n) :
    (univ.filter (fun i => k ≤ rankOf v i)).card = n-k := by
  have hl := rank_count v hk
  let L := (univ.filter (fun i => rankOf v i < k)).card
  let R := (univ.filter (fun i => k ≤ rankOf v i)).card
  have he : L + R = n := by
    dsimp only [L,R]
    rw [card_filter,card_filter,← sum_add_distrib]
    have h (i : Fin n) : (if rankOf v i < k then 1 else 0) +
        (if k ≤ rankOf v i then 1 else 0) = (1:ℕ) := by split_ifs <;> omega
    simp only [h,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
  change R = _
  change L = k at hl
  omega

theorem value_le_count (hk : k < n) :
    k+1 ≤ (univ.filter (fun i => v i ≤ value v k)).card := by
  have hs : univ.filter (fun i => rankOf v i < k+1) ⊆
      univ.filter (fun i => v i ≤ value v k) := by
    intro i hi
    rw [mem_filter]
    exact ⟨mem_univ _, (value_rank v i).symm.le.trans
      (value_mono v (Nat.le_of_lt_succ (mem_filter.mp hi).2) hk)⟩
  exact (rank_count v hk).symm.le.trans (card_le_card hs)

theorem value_ge_count (hk : k < n) :
    n-k ≤ (univ.filter (fun i => value v k ≤ v i)).card := by
  have hs : univ.filter (fun i => k ≤ rankOf v i) ⊆
      univ.filter (fun i => value v k ≤ v i) := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _, (value_mono v (mem_filter.mp hi).2
      (rank_lt v i)).trans_eq (value_rank v i)⟩
  exact (rank_count_ge v hk.le).symm.le.trans (card_le_card hs)

theorem value_lt_count (hk : k < n) :
    (univ.filter (fun i => v i < value v k)).card ≤ k := by
  have hs : univ.filter (fun i => v i < value v k) ⊆
      univ.filter (fun i => rankOf v i < k) := by
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _,lt_of_not_ge fun hr => ?_⟩
    exact (mem_filter.mp hi).2.not_ge ((value_mono v hr (rank_lt v i)).trans_eq (value_rank v i))
  exact (card_le_card hs).trans_eq (rank_count v hk.le)

theorem value_gt_count (hk : k < n) :
    (univ.filter (fun i => value v k < v i)).card ≤ n-(k+1) := by
  have hs : univ.filter (fun i => value v k < v i) ⊆
      univ.filter (fun i => k+1 ≤ rankOf v i) := by
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _,Nat.succ_le_of_lt (lt_of_not_ge fun hr => ?_)⟩
    exact (mem_filter.mp hi).2.not_ge ((value_rank v i).symm.le.trans (value_mono v hr hk))
  exact (card_le_card hs).trans_eq (rank_count_ge v hk)

theorem value_gap (i : Fin n) (hk : k+1 < n) (h : value v k < v i) :
    value v (k+1) ≤ v i := by
  have hr : k < rankOf v i := by
    by_contra! hh
    exact h.not_ge ((value_rank v i).symm.le.trans (value_mono v hh (by omega)))
  exact (value_mono v hr (rank_lt v i)).trans_eq (value_rank v i)

#print axioms value_ge_count
#print axioms value_gt_count
end OddCycle
