import TourOrder
import SpikeRay

/-! # Convex boundary order for the four-site extremising family -/
open scoped Fin.NatCast
noncomputable section
namespace OddCycle.Spike
open Balanced.Single
variable {n m : ℕ}

private theorem interval [NeZero n] (a b : ℕ) (ha : a ≤ b) (hb : b ≤ n) :
    Run {i : Fin n | a ≤ i.val ∧ i.val < b} := by
  rcases ha.eq_or_lt with h|h
  · exact ⟨0,0,Nat.zero_le _,fun i => iff_of_false
      (fun hi => by have := hi.1; have := hi.2; omega) (Nat.not_lt_zero _)⟩
  refine ⟨0+(a:Fin n),b-1+1-a,by omega,?_⟩
  intro i
  rw [Set.mem_setOf_eq,Tour.offset_iff 0 i a (b-1) (by omega) (by omega),sub_zero]
  omega

private theorem complement [NeZero n] (s : Set (Fin n)) (h : Run s) : Run sᶜ := by
  obtain ⟨a,k,hk,ha⟩ := h
  refine ⟨a+(k:Fin n),n-k,Nat.sub_le _ _,?_⟩
  intro i
  rw [Set.mem_compl_iff,ha,not_lt,sub_add_eq_sub_sub]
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

def mask (m : ℕ) (x y u v : Prop) (i : Fin (2*m+1)) : Prop :=
  if i.val < m-1 then x else if i.val < m then y else if i.val < 2*m then u else v

set_option maxHeartbeats 500000 in
private theorem low (hm : 2 ≤ m) (x y u : Prop) (h : x → u → y) :
    Run {i | mask m x y u False i} := by
  classical
  let a := if x then 0 else if y then m-1 else m
  let b := if u then 2*m else if y then m else if x then m-1 else m
  have hab : a ≤ b := by unfold a b; split_ifs <;> omega
  have hb : b ≤ 2*m+1 := by unfold b; split_ifs <;> omega
  have he : {i | mask m x y u False i} =
      {i : Fin (2*m+1) | a ≤ i.val ∧ i.val < b} := by
    ext i
    simp only [Set.mem_setOf_eq,mask,a,b]
    split_ifs <;> grind
  rw [he]
  exact interval _ _ hab hb

theorem four (hm : 2 ≤ m) (x y u v : Prop) (h₁ : ¬ v → x → u → y)
    (h₂ : v → ¬ x → ¬ u → ¬ y) : Run {i | mask m x y u v i} := by
  by_cases hv : v
  · have hh : {i | mask m x y u v i} = {i | mask m (¬ x) (¬ y) (¬ u) False i}ᶜ := by
      ext i
      simp only [Set.mem_setOf_eq,Set.mem_compl_iff,mask]
      split_ifs <;> simp [hv]
    rw [hh]
    exact complement _ (low hm _ _ _ (h₂ hv))
  · simpa only [show v=False from propext (iff_false_intro hv)] using low hm x y u (h₁ hv)

def polygon (m : ℕ) (x y u v : Plane) (i : Fin (2*m+1)) : Plane :=
  if i.val < m-1 then x else if i.val < m then y else if i.val < 2*m then u else v

theorem boundary (hm : 2 ≤ m) (P Q : Plane) (a b s : ℝ)
    (hb : 0 < b) (hab : b ≤ a) (hs : 0 < s) :
    BoundaryOrder (polygon m (s • direction P Q a b) 0 (-P) (-Q)) := by
  intro X c
  let x := s • direction P Q a b
  have he : {i | c < X (polygon m x 0 (-P) (-Q) i)} =
      {i | mask m (c < X x) (c < X 0) (c < X (-P)) (c < X (-Q)) i} := by
    ext i
    simp only [Set.mem_setOf_eq,mask,polygon]
    split_ifs <;> rfl
  rw [he]
  have hx : X x = s*(b*X (-Q)-a*X (-P)) := by
    simp only [x,direction,map_smul,map_sub,map_neg,smul_eq_mul]
    ring
  apply four hm
  · intro hv hhigh hu
    rw [map_zero]
    by_contra! h₀
    have hp := mul_le_mul_of_nonneg_right hab (h₀.trans hu.le)
    have hq := mul_le_mul_of_nonneg_left ((not_lt.mp hv).trans hu.le) hb.le
    have hh : b*X (-Q)-a*X (-P) ≤ 0 := by linarith only [hp,hq]
    linarith only [hx,hhigh,h₀,mul_nonpos_of_nonneg_of_nonpos hs.le hh]
  · intro hv hx' hu hy
    rw [map_zero] at hy
    have hp := mul_le_mul_of_nonpos_right hab ((not_lt.mp hu).trans hy.le)
    have hq := mul_le_mul_of_nonneg_left ((not_lt.mp hu).trans hv.le) hb.le
    have hh : 0 ≤ b*X (-Q)-a*X (-P) := by linarith only [hp,hq]
    linarith only [hx,not_lt.mp hx',hy,mul_nonneg hs.le hh]

#print axioms four
#print axioms boundary
end OddCycle.Spike
