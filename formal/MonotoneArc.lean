import Aspect

/-! # A projected extreme can be reached along a monotone boundary arc -/
open Finset
open scoped Fin.NatCast
noncomputable section
namespace OddCycle
variable {n : ℕ} [NeZero n]

def between (a b : Fin n) := win a (b-a).val

theorem between_sum (v : Fin n → ℝ) (a b : Fin n) :
    ∑ i ∈ between a b, (v (i+1)-v i) = v b - v a := by
  rw [between,sum_changes v a (Fin.isLt _).le,Fin.cast_val_eq_self,add_sub_cancel]

theorem between_nested (a b c : Fin n) (h : (b-a).val ≤ (c-a).val) :
    between b c ⊆ between a c := by
  intro i hi
  rw [between,mem_win] at hi ⊢
  rw [show i-b=(i-a)-(b-a) by abel,show c-b=(c-a)-(b-a) by abel,
    fin_diff (b-a) (i-a),fin_diff (b-a) (c-a)] at hi
  split_ifs at hi <;> omega

theorem between_disjoint (a b c : Fin n) (h : (b-a).val ≤ (c-a).val) :
    ∀ i ∈ between b c, i ∉ between a b := by
  intro i hi
  rw [between,mem_win] at hi ⊢
  rw [show i-b=(i-a)-(b-a) by abel,show c-b=(c-a)-(b-a) by abel,
    fin_diff (b-a) (i-a),fin_diff (b-a) (c-a)] at hi
  split_ifs at hi <;> omega

theorem monotone_arc (v : Fin n → ℝ) (ho : ∀ c, Run {i | c < v i}) (z r : Fin n)
    (hz : ∀ i, v i ≤ v z) :
    (∀ i ∈ between r z, v i ≤ v (i+1)) ∨ (∀ i ∈ between z r, v (i+1) ≤ v i) := by
  let a := Tuple.sort v 0
  let f (i : Fin n) := if i ∈ between a z then v (i+1) - v i else 0
  have hsum : ∑ i, f i = ∑ i, max 0 (v (i+1) - v i) := by
    have he : v z = value v (n-1) := le_antisymm (value_bounds v z).2 (hz _)
    change (∑ i, if i ∈ between a z then v (i+1) - v i else 0) = rise v
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,between_sum,he,rise_eq v ho]
    rfl
  have hle (i : Fin n) (_ : i ∈ univ) : f i ≤ max 0 (v (i+1) - v i) := by
    unfold f
    split
    exacts [le_max_right _ _,le_max_left _ _]
  have heq := (sum_eq_sum_iff_of_le hle).mp hsum
  rcases le_total (r-a).val (z-a).val with h|h
  · left
    intro i hi
    have hh := heq i (mem_univ _)
    unfold f at hh
    rw [if_pos (between_nested a r z h hi)] at hh
    exact sub_nonneg.mp ((le_max_left _ _).trans_eq hh.symm)
  · right
    intro i hi
    have hh := heq i (mem_univ _)
    unfold f at hh
    rw [if_neg (between_disjoint a z r h i hi)] at hh
    exact sub_nonpos.mp ((le_max_right _ _).trans_eq hh.symm)

#print axioms monotone_arc
end OddCycle
