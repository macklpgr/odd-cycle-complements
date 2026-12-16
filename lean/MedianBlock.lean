import Cycle

/-!
# Fitting nested cyclic intervals

A strict and a weak cut at the same level can differ by ties on either side.
We insert an interval of the specified length between the two runs.
-/
open Finset
open scoped Fin.NatCast
noncomputable section
namespace OddCycle.Median
variable {n : ℕ} [NeZero n]

theorem index_recover (a i : Fin n) : a + ((i-a).val : Fin n) = i := by
  rw [Fin.cast_val_eq_self]
  abel

theorem run_card (s : Fin n → Prop) [DecidablePred s] (a : Fin n) (k : ℕ) (hk : k ≤ n)
    (hs : ∀ i, s i ↔ (i-a).val < k) : (univ.filter s).card = k := by
  rw [← card_range k]
  refine card_bij (fun i _ => (i-a).val) ?_ ?_ ?_
  · intro i hi
    exact mem_range.mpr ((hs i).mp (mem_filter.mp hi).2)
  · intro i _ j _ he
    have hg : i-a = j-a := Fin.ext he
    simpa only [sub_add_cancel] using congrArg (fun x : Fin n => x+a) hg
  · intro j hj
    have hj' := mem_range.mp hj
    have he : (a+(j:Fin n)-a).val = j := by
      rw [add_sub_cancel_left, Fin.val_cast_of_lt (hj'.trans_le hk)]
    refine ⟨a+(j:Fin n), mem_filter.mpr ⟨mem_univ _,(hs _).mpr ?_⟩, he⟩
    rw [he]
    exact hj'

theorem weak_run (p : Fin n → Plane) (hp : BoundaryOrder p) (X : Plane →ₗ[ℝ] ℝ)
    (c : ℝ) : Run {i | c ≤ X (p i)} := by
  obtain ⟨a,k,hk,h⟩ := hp (-X) (-c)
  refine ⟨a+(k:Fin n),n-k,Nat.sub_le _ _,?_⟩
  intro i
  have hh := h i
  simp only [Set.mem_setOf_eq,LinearMap.neg_apply,neg_lt_neg_iff] at hh
  rw [Set.mem_setOf_eq,← not_lt,hh,not_lt,sub_add_eq_sub_sub]
  rcases hk.eq_or_lt with he|hlt
  · subst k
    have hi := (i-a).isLt
    omega
  change k ≤ (i-a).val ↔ (n-(k:Fin n).val+(i-a).val)%n < n-k
  rw [Fin.val_cast_of_lt hlt]
  by_cases hi : k ≤ (i-a).val
  · rw [show n-k+(i-a).val = ((i-a).val-k)+n by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-- A nonempty run contained in a proper run cannot wrap past its end. -/
theorem offset_bound {a b : Fin n} {k l : ℕ} (hk : 0 < k) (hl : l < n)
    (hs : ∀ i : Fin n, (i-a).val < k → (i-b).val < l) :
    (a-b).val + k ≤ l := by
  have ha := hs a (by simpa only [sub_self,Fin.val_zero] using hk)
  by_contra! hm
  let r := l-(a-b).val
  have hr : r < k := by unfold r; omega
  have hr' : r < n := by unfold r; omega
  have hi := hs (a+(r:Fin n)) (by rw [add_sub_cancel_left,Fin.val_cast_of_lt hr']; exact hr)
  have he : a+(r:Fin n)-b = (l:Fin n) := by
    have hx : (a-b).val+r = l := Nat.add_sub_of_le ha.le
    calc
      a+(r:Fin n)-b = (a-b)+(r:Fin n) := by abel
      _ = (((a-b).val+r:ℕ):Fin n) := by rw [Nat.cast_add,Fin.cast_val_eq_self]
      _ = (l:Fin n) := by rw [hx]
  rw [he,Fin.val_cast_of_lt hl] at hi
  exact (lt_irrefl l) hi

theorem nesting {a b : Fin n} {k l t : ℕ} (he : a = b+(t:Fin n))
    (ht : t+k ≤ l) (hl : l ≤ n) (i : Fin n) (hi : (i-a).val < k) :
    (i-b).val < l := by
  have hx : i-b = ((t+(i-a).val:ℕ):Fin n) := by
    rw [Nat.cast_add, Fin.cast_val_eq_self,he]
    abel
  rw [hx,Fin.val_cast_of_lt (by omega)]
  omega

theorem insert_run {a b : Fin n} {k m l : ℕ}
    (hk : 0 < k) (hkm : k ≤ m) (hml : m ≤ l) (hl : l ≤ n)
    (hs : ∀ i : Fin n, (i-a).val < k → (i-b).val < l) :
    ∃ c : Fin n, (∀ i, (i-a).val < k → (i-c).val < m) ∧
      (∀ i, (i-c).val < m → (i-b).val < l) := by
  rcases hl.eq_or_lt with he|hlt
  · subst l
    exact ⟨a, fun _ h => h.trans_le hkm, fun i _ => (i-b).isLt⟩
  have hd := offset_bound hk hlt hs
  let d := (a-b).val
  let j := min d (l-m)
  have hj : j+m ≤ l := by unfold j; omega
  have hjd : j ≤ d := min_le_left _ _
  have hk' : d-j+k ≤ m := by unfold j d; omega
  have he : a = b+(j:Fin n)+((d-j:ℕ):Fin n) := by
    rw [add_assoc, ← Nat.cast_add,Nat.add_sub_of_le hjd]
    exact (index_recover b a).symm
  exact ⟨b+(j:Fin n),nesting he hk' (hml.trans hl),nesting rfl hj hl⟩

theorem median_window {m : ℕ} (p : Fin n → Plane) (hp : BoundaryOrder p)
    (X : Plane →ₗ[ℝ] ℝ) (c : ℝ)
    (hc₁ : (univ.filter (fun i => c < X (p i))).card ≤ m)
    (hc₂ : m ≤ (univ.filter (fun i => c ≤ X (p i))).card)
    (hne : ∃ i, c < X (p i)) :
    ∃ i : Fin n, (∀ z, c < X (p z) → (z-i).val < m) ∧
      (∀ z, (z-i).val < m → c ≤ X (p z)) := by
  obtain ⟨a,k,hk,ha⟩ := hp X c
  obtain ⟨b,l,hl,hb⟩ := weak_run p hp X c
  simp only [Set.mem_setOf_eq] at ha hb
  rw [run_card _ a k hk ha] at hc₁
  rw [run_card _ b l hl hb] at hc₂
  obtain ⟨z,hz⟩ := hne
  have hk₀ : 0 < k := (Nat.zero_le _).trans_lt ((ha z).mp hz)
  obtain ⟨i,hi,hj⟩ := insert_run hk₀ hc₁ hc₂ hl
    (fun x hx => (hb x).mp ((ha x).mpr hx).le)
  exact ⟨i,fun x hx => hi x ((ha x).mp hx),fun x hx => (hb x).mpr (hj x hx)⟩

#print axioms weak_run
#print axioms insert_run
#print axioms median_window
end OddCycle.Median
