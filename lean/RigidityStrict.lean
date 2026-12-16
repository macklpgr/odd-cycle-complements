import Rigidity

/-! # Strict inequality for injective and collinear images -/
open CapsetPaper.Geom
open scoped Fin.NatCast
noncomputable section
namespace OddCycle.Tomar
open Rigid

variable {m : ℕ} {Y : Type*} [MetricSpace Y]

theorem Rigid.long_lt (m : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    long m σ < 2*short m σ := by
  have h : 2*short m σ-long m σ = (2*(m:ℝ)+3)/(4*((m:ℝ)+1)^2)*σ := by
    unfold short long
    field_simp
    ring
  apply sub_pos.mp
  rw [h]
  positivity

private theorem distinct (hm : 2 ≤ m) (i : Fin (2*m+1)) :
    i+((1:ℕ):Fin (2*m+1)) ≠ i := by
  intro he
  have h := add_left_cancel (he.trans (add_zero i).symm)
  have hv := congrArg Fin.val h
  rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega), Fin.val_zero] at hv
  exact Nat.one_ne_zero hv

theorem cat0_injective_strict (hm : 2 ≤ m) (hY : IsCAT0 Y) (x : Fin (2*m+1) → Y)
    (hi : Function.Injective x) :
    edgeSum (cycleCompl (2*m+1)) (distances x) < Lm m * Cq (distances x) := by
  have hx : ∃ i j, x i ≠ x j := ⟨_,_,hi.ne (distinct hm 0)⟩
  apply lt_of_le_of_ne (cat0_odd_complement hm hY x)
  intro he
  obtain ⟨i,h,_⟩ := (cat0_rigidity hm hY x hx).mp he
  exact distinct hm i (hi (h.1.1 1 (by omega)))

private theorem line_impossible (A B K a b : ℝ) (ha : 0 < a) (hb : a < 2*b)
    (hab : |A-B| = a) (hak : |A-K| = b) (hbk : |B-K| = b) : False := by
  rcases le_total 0 (A-B) with h₁|h₁ <;>
    rcases le_total 0 (A-K) with h₂|h₂ <;>
    rcases le_total 0 (B-K) with h₃|h₃ <;>
    simp only [abs_of_nonneg, abs_of_nonpos, h₁, h₂, h₃] at hab hak hbk <;> linarith

/-- The collinearity premise only requires an isometric representation of
the finite distance matrix on the line. -/
theorem cat0_line_strict (hm : 2 ≤ m) (hY : IsCAT0 Y) (x : Fin (2*m+1) → Y)
    (hx : ∃ i j, x i ≠ x j)
    (hL : ∃ T : Fin (2*m+1) → ℝ, ∀ i j, dist (x i) (x j) = |T i-T j|) :
    edgeSum (cycleCompl (2*m+1)) (distances x) < Lm m * Cq (distances x) := by
  apply lt_of_le_of_ne (cat0_odd_complement hm hY x)
  intro he
  obtain ⟨σ,hσ,i,_,hab,hak,hbk⟩ := (cat0_equality_criterion hm hY x hx).mp he
  obtain ⟨T,hT⟩ := hL
  rw [hT] at hab hak hbk
  exact line_impossible _ _ _ _ _ (deficit_pos m hσ).1 (long_lt m hσ) hab hak hbk

#print axioms cat0_injective_strict
#print axioms cat0_line_strict
end OddCycle.Tomar
