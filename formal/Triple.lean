import Moments

/-!
# The three-direction estimate

A nonnegative angular weight is put on three independent edges. Its marginals
allow us to test any symmetric kernel with a lower bound on triangle sums.
-/
open Finset
noncomputable section
namespace OddCycle

section General
variable {I : Type} [Fintype I] {p x y : I → ℝ} {η : ℝ}

def tri (x y : I → ℝ) (i j k : I) : ℝ :=
  K x y i j * (K x y j k * K x y k i)

theorem Axes.tri_nonneg (h : Axes p x y η) (i j k : I) : 0 ≤ tri x y i j k :=
  mul_nonneg (h.K_nonneg i j) (mul_nonneg (h.K_nonneg j k) (h.K_nonneg k i))

theorem Axes.tri_mass (h : Axes p x y η) :
    three p (tri x y) = 3 * det η := by
  unfold three two tri
  simp only [avg_smul, h.K_convolution]
  exact h.KB_mass

theorem Axes.tri_reduce (h : Axes p x y η) (δ : I → I → ℝ) :
    three p (fun i j k => tri x y i j k * δ i j) =
      two p (fun i j => K x y i j * (δ i j * B x y η i j)) := by
  unfold three two tri
  apply congrArg (avg p)
  funext i
  apply congrArg (avg p)
  funext j
  rw [avg_right,avg_smul,h.K_convolution]
  ring

theorem Axes.tri_first (h : Axes p x y η) (δ : I → I → ℝ) (N : ℝ)
    (hδ : ∀ i j k, N ≤ δ i j + δ j k + δ k i) :
    N * det η ≤ two p (fun i j => K x y i j * (δ i j * B x y η i j)) := by
  let F := fun i j k => tri x y i j k * δ i j
  have hsum : three p (fun i j k => N * tri x y i j k) ≤
      three p (fun i j k => F i j k + F j k i + F k i j) := by
    apply three_mono h.pos
    intro i j k
    have hh := mul_le_mul_of_nonneg_left (hδ i j k) (h.tri_nonneg i j k)
    dsimp only [F,tri] at *
    linarith only [hh]
  have h₁ := three_cycle p F
  have h₂ := three_cycle p (fun i j k => F j k i)
  rw [three_smul, h.tri_mass, three_add, three_add, h₂, h₁] at hsum
  change _ ≤ three p F + three p F + three p F at hsum
  rw [← h.tri_reduce]
  change _ ≤ three p F
  linarith only [hsum]

theorem Axes.tri_second (h : Axes p x y η) (δ : I → I → ℝ) (N : ℝ)
    (hN : 0 ≤ N) (hδ : ∀ i j k, N ≤ δ i j + δ j k + δ k i) :
    N^2 * det η ≤ (2 * (1+det η)) * two p (fun i j => K x y i j * δ i j ^ 2) := by
  have hd : 0 ≤ det η := mul_nonneg h.lo (by linarith only [h.hi])
  have hu : 0 ≤ two p (fun i j => K x y i j * δ i j ^ 2) := by
    rw [← two_const p h.prob 0]
    exact two_mono h.pos fun i j => mul_nonneg (h.K_nonneg i j) (sq_nonneg _)
  rcases hd.eq_or_lt with hz|hd
  · rw [← hz]
    linarith only [hu]
  have hc := two_cs p (K x y) δ (B x y η) h.pos h.K_nonneg
  have hsq := pow_le_pow_left₀ (mul_nonneg hN hd.le) (h.tri_first δ N hδ) 2
  have hf := (hsq.trans hc).trans (mul_le_mul_of_nonneg_left h.KB_second hu)
  apply le_of_mul_le_mul_left _ hd
  linarith only [hf]

end General

section Circle
variable {n : ℕ}

theorem fin_diff (i j : Fin n) :
    (j-i).val = if i.val ≤ j.val then j.val-i.val else n-i.val+j.val := by
  rw [Fin.sub_def, Fin.val_mk]
  split
  next h =>
    rw [show n-i.val+j.val = (j.val-i.val) + n by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)
  next h => exact Nat.mod_eq_of_lt (by omega)

theorem sep_comm (i j : Fin n) : sep i j = sep j i := min_comm _ _

theorem sep_triangle_perim (i j k : Fin n) : sep i j + sep j k + sep k i ≤ n := by
  unfold sep
  simp only [fin_diff]
  split_ifs <;> omega

theorem gap_triangle (i j k : Fin n) : (n:ℝ)/2 ≤ gap i j + gap j k + gap k i := by
  have hs : (sep i j:ℝ) + (sep j k:ℝ) + (sep k i:ℝ) ≤ n := by
    exact_mod_cast sep_triangle_perim i j k
  unfold gap
  linarith only [hs]

/-- The sharp three-direction bound used in the small numerical cases. -/
theorem Axes.circle_bound {p x y : Fin n → ℝ} {η : ℝ} (h : Axes p x y η) :
    (n:ℝ)^2 * det η ≤ 8 * (1+det η) * two p (fun i j => K x y i j * gap i j ^ 2) := by
  linarith only [h.tri_second gap (n/2) (by positivity) gap_triangle]

end Circle

#print axioms Axes.tri_second
#print axioms Axes.circle_bound
end OddCycle
