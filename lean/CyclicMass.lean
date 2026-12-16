import CyclicTransport

/-!
# Tomar's probability vector and identity (25)

For every pseudometric, this is an exact algebraic identity. No assumption
about the origin of the pseudometric or tensor geometry is needed.
-/
open Finset
open scoped Fin.NatCast
noncomputable section
namespace OddCycle

namespace Transport
variable {n : ℕ}
variable {E : Type*} [PseudoMetricSpace E]

def witness (m : ℕ) (k i : Fin n) : ℝ :=
  ((m:ℝ)+1-(if i=k then 1 else 0)) / ((m:ℝ)*(2*(m:ℝ)+3))

theorem witness_at (m : ℕ) (hm : 0 < m) (k : Fin n) :
    witness m k k = 1/(2*(m:ℝ)+3) := by
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  rw [witness, if_pos rfl, add_sub_cancel_right]
  field_simp

theorem witness_off (m : ℕ) (k i : Fin n) (hi : i ≠ k) :
    witness m k i = ((m:ℝ)+1)/((m:ℝ)*(2*(m:ℝ)+3)) := by
  rw [witness,if_neg hi,sub_zero]

theorem witness_nonneg (m : ℕ) (hm : 0 < m) (k i : Fin n) : 0 ≤ witness m k i := by
  by_cases h : i = k
  · subst i
    rw [witness_at m hm]
    positivity
  · rw [witness_off m k i h]
    positivity

theorem witness_linear (m : ℕ) (k : Fin n) (g : Fin n → ℝ) :
    (∑ i, witness m k i * g i) =
    (((m:ℝ)+1) * ∑ i, g i - g k) / ((m:ℝ)*(2*(m:ℝ)+3)) := by
  simp only [witness,div_mul_eq_mul_div,sub_mul,ite_mul,one_mul,zero_mul,
    ← sum_div,sum_sub_distrib,← mul_sum,sum_ite_eq',mem_univ,if_true]

theorem witness_normalized (m : ℕ) (hm : 0 < m) (hn : n = 2*m+1) (k : Fin n) :
    ∑ i, witness m k i = 1 := by
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hn' : (n:ℝ) = 2*(m:ℝ)+1 := by exact_mod_cast hn
  have h := witness_linear m k (fun _ => 1)
  simp only [mul_one,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,hn'] at h
  rw [h]
  field_simp
  ring

theorem witness_quadratic (m : ℕ) (hm : 0 < m) (p : Fin n → E) (k : Fin n) :
    (∑ i, ∑ j, witness m k i * witness m k j * dist (p i) (p j)) =
    (((m:ℝ)+1)^2 * (2*total p) - 2*((m:ℝ)+1)*row p k) /
      ((m:ℝ)*(2*(m:ℝ)+3))^2 := by
  let F := fun i => ∑ j, witness m k j * dist (p i) (p j)
  have ho : (∑ i, ∑ j, witness m k i * witness m k j * dist (p i) (p j)) =
      ∑ i, witness m k i * F i := by
    simp only [F,mul_sum,mul_assoc]
  have hi : ∀ i, F i =
      (((m:ℝ)+1)*row p i - dist (p i) (p k)) / ((m:ℝ)*(2*(m:ℝ)+3)) :=
    fun i => witness_linear m k (fun j => dist (p i) (p j))
  have hr : (∑ i, dist (p i) (p k)) = row p k :=
    sum_congr rfl fun _ _ => dist_comm _ _
  have hs : (∑ i, row p i) = 2*total p := by
    unfold total row
    ring
  rw [ho,witness_linear]
  simp only [hi,← sum_div,sum_sub_distrib,← mul_sum,hr,hs,dist_self]
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  field_simp
  ring

variable [NeZero n]

/-- Equation (25) in v5, with unordered distances expressed by the half double sum. -/
theorem score_identity (m : ℕ) (hm : 0 < m) (p : Fin n → E) (k : Fin n) :
    (m:ℝ)^2 * ((((m:ℝ)-1)*(2*(m:ℝ)+3)^2 / (4*((m:ℝ)+1))) *
       (2 * ∑ i, ∑ j, witness m k i * witness m k j * dist (p i) (p j)) -
       (total p - perimeter p)) = score m p k := by
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  rw [witness_quadratic m hm,score]
  field_simp
  ring

theorem mass_of_score (m : ℕ) (hm : 0 < m) (hn : n = 2*m+1) (p : Fin n → E)
    (k : Fin n) (hk : 0 ≤ score m p k) :
    ∃ mass : Fin n → ℝ, (∀ i, 0 ≤ mass i) ∧ ∑ i, mass i = 1 ∧
      total p - perimeter p ≤
        (((m:ℝ)-1)*(2*(m:ℝ)+3)^2 / (4*((m:ℝ)+1))) *
        (2 * ∑ i, ∑ j, mass i * mass j * dist (p i) (p j)) := by
  refine ⟨witness m k,witness_nonneg m hm k,witness_normalized m hm hn k,?_⟩
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  apply sub_nonneg.mp
  apply le_of_mul_le_mul_left _ (pow_pos hp 2)
  rw [mul_zero,score_identity m hm]
  exact hk

end Transport

theorem max_to_mass {m₀ : ℕ} (hm₀ : 2 ≤ m₀) (hs : MaxFrom m₀) : MassFrom m₀ := by
  intro m n inst hm hn p hp
  obtain ⟨k,hk⟩ := hs m n hm hn p hp
  exact Transport.mass_of_score m (by omega) hn p k hk

theorem split_to_mass {m₀ : ℕ} (hm₀ : 2 ≤ m₀) (hs : SplitFrom m₀) : MassFrom m₀ :=
  max_to_mass hm₀ (split_to_max hm₀ hs)

#print axioms Transport.witness_normalized
#print axioms Transport.witness_quadratic
#print axioms Transport.score_identity
#print axioms Transport.mass_of_score
#print axioms max_to_mass
#print axioms split_to_mass
end OddCycle
