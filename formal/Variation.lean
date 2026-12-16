import Quantiles

/-!
# Variation of a linear projection

As the clipping level passes from one order statistic to the next, exactly
one upward edge contributes the new height. Tied levels add nothing.
-/
open Finset
open scoped Fin.NatCast
noncomputable section
namespace OddCycle
variable {n m k : ℕ} [NeZero n]

theorem fin_inc (i : Fin n) : (i+1).val = if i.val+1 < n then i.val+1 else 0 := by
  have hi := i.isLt
  have he : i+1 = ((i.val+1:ℕ):Fin n) := by rw [Nat.cast_add_one,Fin.cast_val_eq_self]
  rw [he,Fin.val_natCast]
  split
  next h => exact Nat.mod_eq_of_lt h
  next h => rw [show i.val+1 = n by omega,Nat.mod_self]

theorem one_rise (a : Fin n) (hk : k < n) (hk' : 0 < k) (i : Fin n) :
    (¬(i-a).val < k) ∧ (i+1-a).val < k ↔ i = a-1 := by
  rw [show i+1-a = (i-a)+1 by abel,fin_inc]
  constructor
  · intro h
    have he : i-a+1 = 0 := by
      apply Fin.ext
      rw [fin_inc,Fin.val_zero]
      split_ifs at * <;> omega
    calc
      i = (i-a+1)+(a-1) := by abel
      _ = a-1 := by rw [he,zero_add]
  · intro h
    have he : (i-a+1).val = 0 := by rw [h,show a-1-a+1 = 0 by abel,Fin.val_zero]
    rw [fin_inc] at he
    split_ifs at *; omega

def rise (v : Fin n → ℝ) := ∑ i, max 0 (v (i+1)-v i)

def clip (v : Fin n → ℝ) (k : ℕ) (i : Fin n) := min (value v k) (v i)

theorem clipped_step (v : Fin n → ℝ) (i : Fin n) (hk : k+1 < n) :
    max 0 (clip v (k+1) (i+1)-clip v (k+1) i) =
    max 0 (clip v k (i+1)-clip v k i) +
      if ¬value v k < v i ∧ value v k < v (i+1) then value v (k+1)-value v k else 0 := by
  have hv := value_mono v (Nat.le_succ k) hk
  unfold clip
  by_cases hi : value v k < v i
  · rw [min_eq_left hi.le]
    have hi' := value_gap v i hk hi
    rw [min_eq_left hi']
    rw [max_eq_left (sub_nonpos.mpr (min_le_left _ _)),max_eq_left (sub_nonpos.mpr (min_le_left _ _))]
    simp [hi]
  · have hi' := le_of_not_gt hi
    rw [min_eq_right hi',min_eq_right (hi'.trans hv)]
    by_cases hj : value v k < v (i+1)
    · rw [min_eq_left hj.le,min_eq_left (value_gap v (i+1) hk hj),
        max_eq_right (sub_nonneg.mpr (hi'.trans hv)),max_eq_right (sub_nonneg.mpr hi'),
        if_pos ⟨hi,hj⟩]
      ring
    · have hj' := le_of_not_gt hj
      rw [min_eq_right hj',min_eq_right (hj'.trans hv)]
      simp [hj]

theorem clip_add (v : Fin n → ℝ) (ho : ∀ c : ℝ, Run {i | c < v i}) (hk : k+1 < n) :
    rise (clip v (k+1)) = rise (clip v k) + (value v (k+1)-value v k) := by
  unfold rise
  simp_rw [clipped_step v _ hk]
  rw [sum_add_distrib]
  congr 1
  rcases (value_mono v (Nat.le_succ k) hk).eq_or_lt with h|h
  · simp [h]
  obtain ⟨a,r,hr,ha⟩ := ho (value v k)
  simp only [Set.mem_setOf_eq] at ha
  have hr₁ : 0 < r :=
    lt_of_le_of_lt (Nat.zero_le _) ((ha (Tuple.sort v ((k+1:ℕ):Fin n))).mp h)
  have hr₂ : r < n := by
    by_contra! he
    have hx := (ha (Tuple.sort v (k:Fin n))).mpr (lt_of_lt_of_le (Fin.isLt _) he)
    exact (lt_irrefl (value v k)) hx
  simp_rw [ha,one_rise a hr₂ hr₁]
  simp

theorem rise_eq (v : Fin n → ℝ) (ho : ∀ c : ℝ, Run {i | c < v i}) :
    rise v = value v (n-1)-value v 0 := by
  have he (j : ℕ) (hj : j < n) : rise (clip v j) = value v j-value v 0 := by
    induction j with
    | zero =>
      have hf : clip v 0 = fun _ => value v 0 := by
        funext i
        exact min_eq_left (value_bounds v i).1
      simp [hf,rise]
    | succ j ih =>
      rw [clip_add v ho hj, ih (by omega)]
      ring
  have hf : clip v (n-1) = v := funext fun i => min_eq_right (value_bounds v i).2
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  simpa only [hf] using he (n-1) (by omega)

def span (v : Fin n → ℝ) := value v (n-1) - value v 0

theorem variation (v : Fin n → ℝ) (ho : ∀ c : ℝ, Run {i | c < v i}) :
    ∑ i, |v (i+1) - v i| = 2 * span v := by
  have he (i : Fin n) : |v (i+1) - v i| = 2 * max 0 (v (i+1)-v i) - (v (i+1)-v i) := by
    rcases le_total (v (i+1)-v i) 0 with h|h
    · rw [abs_of_nonpos h,max_eq_left h]; ring
    · rw [abs_of_nonneg h,max_eq_right h]; ring
  simp_rw [he]
  have hh : ∑ i, v (i+1) = ∑ i, v i := Equiv.sum_comp (Equiv.addRight 1) v
  rw [sum_sub_distrib,← mul_sum,sum_sub_distrib,hh]
  change 2 * rise v - _ = _
  rw [rise_eq v ho,sub_self,sub_zero]
  rfl

#print axioms variation
end OddCycle
