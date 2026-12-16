import Cycle

/-!
# A cyclic order criterion in terms of signed increments

After cutting a cyclic list at a low value, any hole in the set above a
threshold would give four strictly alternating changes of value.
-/
open Finset
open scoped Fin.NatCast
noncomputable section
namespace OddCycle.Tour
variable {n : ℕ} [NeZero n]

def NoAlternation (n : ℕ) (g : ℕ → ℝ) : Prop :=
  ∀ i j k l : ℕ, i < j → j < k → k < l → l < n →
    0 < g i → g j < 0 → 0 < g k → g l < 0 → False

theorem rise (x : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) (h : x a < x b) :
    ∃ i : ℕ, a ≤ i ∧ i < b ∧ 0 < x (i+1)-x i := by
  by_contra! bad
  have hdec (j : ℕ) (haj : a ≤ j) (hjb : j ≤ b) : x j ≤ x a := by
    induction haj with
    | refl => exact le_rfl
    | @step j h₀ ih =>
      exact (sub_nonpos.mp (bad j h₀ hjb)).trans (ih (by omega))
  exact h.not_ge (hdec b hab le_rfl)

theorem fall (x : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) (h : x b < x a) :
    ∃ i : ℕ, a ≤ i ∧ i < b ∧ x (i+1)-x i < 0 := by
  obtain ⟨i,hi,hj,hk⟩ := rise (fun k => -x k) a b hab (neg_lt_neg h)
  exact ⟨i,hi,hj,sub_neg.mpr (neg_lt_neg_iff.mp (sub_pos.mp hk))⟩

omit [NeZero n] in
theorem no_holes (x : ℕ → ℝ) (c : ℝ) (h₀ : x 0 ≤ c) (hn : x n ≤ c)
    (hg : NoAlternation n (fun i => x (i+1)-x i))
    (a b k : ℕ) (hab : a ≤ b) (hbk : b ≤ k) (hk : k ≤ n)
    (ha : c < x a) (hc : c < x k) : c < x b := by
  by_contra! hb
  obtain ⟨i,_,hia,h₁⟩ := rise x 0 a (Nat.zero_le _) (h₀.trans_lt ha)
  obtain ⟨j,haj,hjb,h₂⟩ := fall x a b hab (hb.trans_lt ha)
  obtain ⟨r,hbr,hrk,h₃⟩ := rise x b k hbk (hb.trans_lt hc)
  obtain ⟨s,hks,hsn,h₄⟩ := fall x k n hk (hn.trans_lt hc)
  exact hg i j r s (hia.trans_le haj) (hjb.trans_le hbr) (hrk.trans_le hks) hsn h₁ h₂ h₃ h₄

theorem offset_iff (z q : Fin n) (a k : ℕ) (ha : a ≤ k) (hk : k < n) :
    (q-(z+(a:Fin n))).val < k+1-a ↔ a ≤ (q-z).val ∧ (q-z).val ≤ k := by
  constructor
  · intro h
    have he : q-z = ((a+(q-(z+(a:Fin n))).val : ℕ) : Fin n) := by
      rw [Nat.cast_add,Fin.cast_val_eq_self]
      abel
    rw [he,Fin.val_cast_of_lt (by omega)]
    omega
  · intro h
    have he : q-(z+(a:Fin n)) = (((q-z).val-a : ℕ) : Fin n) := by
      rw [sub_add_eq_sub_sub]
      apply sub_eq_iff_eq_add.mpr
      rw [← Nat.cast_add,Nat.sub_add_cancel h.1,Fin.cast_val_eq_self]
    rw [he,Fin.val_cast_of_lt (by omega)]
    omega

def diff (v : Fin n → ℝ) (z : Fin n) (i : ℕ) : ℝ :=
  v (z+(i:Fin n)+1) - v (z+(i:Fin n))

/-- Zero increments, including repeated vertices, need no sign choice. -/
theorem run_of_steps (v : Fin n → ℝ) (c : ℝ)
    (hg : ∀ z : Fin n, NoAlternation n (diff v z)) : Run {i | c < v i} := by
  by_cases high : ∀ i, c < v i
  · exact ⟨0,n,le_rfl,fun i => iff_of_true (high i) (i-0).isLt⟩
  push_neg at high
  obtain ⟨z,hz⟩ := high
  let x : ℕ → ℝ := fun i => v (z+(i:Fin n))
  have h₀ : x 0 ≤ c := by simpa only [x,Nat.cast_zero,add_zero] using hz
  have hn : x n ≤ c := by simpa [x] using hz
  have hx (q : Fin n) : x (q-z).val = v q := by
    dsimp only [x]
    rw [Fin.cast_val_eq_self,add_sub_cancel]
  have hs : NoAlternation n (fun i => x (i+1)-x i) := by
    simpa only [x,Nat.cast_add,Nat.cast_one,← add_assoc,diff] using hg z
  let s := (range n).filter (fun i => c < x i)
  by_cases hs' : s.Nonempty
  · let a := s.min' hs'
    let k := s.max' hs'
    have ha : a ∈ s := min'_mem s hs'
    have hk : k ∈ s := max'_mem s hs'
    have hak : a ≤ k := min'_le s _ hk
    have hkn := mem_range.mp (mem_filter.mp hk).1
    refine ⟨z+(a:Fin n),k+1-a,by omega,?_⟩
    intro q
    rw [Set.mem_setOf_eq,offset_iff z q a k hak hkn,← hx q]
    constructor
    · intro h
      have hm : (q-z).val ∈ s := mem_filter.mpr ⟨mem_range.mpr (q-z).isLt,h⟩
      exact ⟨min'_le s _ hm,le_max' s _ hm⟩
    · intro h
      exact no_holes x c h₀ hn hs a _ k h.1 h.2 hkn.le
        (mem_filter.mp ha).2 (mem_filter.mp hk).2
  · refine ⟨z,0,Nat.zero_le _,?_⟩
    intro q
    rw [Set.mem_setOf_eq,← hx q]
    exact iff_of_false (fun h => hs' ⟨_,mem_filter.mpr ⟨mem_range.mpr (q-z).isLt,h⟩⟩)
      (Nat.not_lt_zero _)

#print axioms run_of_steps
end OddCycle.Tour
