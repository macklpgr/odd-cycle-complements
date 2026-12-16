import Paths
import Constants

/-!
# From the perimeter deficit to a pair of edge indices

The probability distribution is normalized by perimeter. Coordinates of
vertices in this file retain their original scale.
-/
open Finset
open scoped Fin.NatCast
noncomputable section
namespace OddCycle

variable {n m : ℕ} [NeZero n]

/-- A principal coordinate frame with its two lists of direction cosines. -/
structure Frame (p : Fin n → Plane) where
  X : Plane →ₗ[ℝ] ℝ
  Y : Plane →ₗ[ℝ] ℝ
  coords : ∀ z, ‖z‖^2 = (X z)^2+(Y z)^2
  w : Fin n → ℝ
  x : Fin n → ℝ
  y : Fin n → ℝ
  η : ℝ
  axes : Axes w x y η
  pos : 0 < perimeter p
  mass : ∀ i, perimeter p * w i = length p i
  dx : ∀ i, length p i * x i = X (p (i+1)) - X (p i)
  dy : ∀ i, length p i * y i = Y (p (i+1)) - Y (p i)

variable {p : Fin n → Plane} (F : Frame p)

theorem sum_changes (v : Fin n → ℝ) (a : Fin n) {k : ℕ} (hk : k ≤ n) :
    ∑ i ∈ win a k, (v (i+1) - v i) = v (a+(k:Fin n)) - v a := by
  rw [win_sum a hk]
  simpa only [Nat.cast_succ, ← add_assoc,Nat.cast_zero,add_zero] using
    sum_range_sub (fun j => v (a+(j:Fin n))) k

theorem Frame.square_win (a : Fin n) {k : ℕ} (hk : k ≤ n) :
    (∑ i ∈ win a k, ∑ j ∈ win a k, (perimeter p)^2 *
      (F.w i * (F.w j * K F.x F.y i j))) = arc p a k ^ 2 - chord p a k ^ 2 := by
  have e (i j : Fin n) : (perimeter p)^2 * (F.w i * (F.w j * K F.x F.y i j)) =
      length p i * length p j -
      ((F.X (p (i+1))-F.X (p i))*(F.X (p (j+1))-F.X (p j)) +
       (F.Y (p (i+1))-F.Y (p i))*(F.Y (p (j+1))-F.Y (p j))) := by
    rw [← F.dx,← F.dx,← F.dy,← F.dy,← F.mass,← F.mass]
    unfold K
    ring
  simp only [e,sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul]
  simp only [← sum_sub_distrib]
  rw [sum_changes (fun i => F.X (p i)) a hk, sum_changes (fun i => F.Y (p i)) a hk,
      chord,dist_eq_norm,F.coords,map_sub,map_sub,arc]
  ring

theorem Frame.deficit_win (a : Fin n) {k : ℕ} (hk : k ≤ n) :
    (∑ i ∈ win a k, ∑ j ∈ win a k, (perimeter p)^2 *
      (F.w i * (F.w j * K F.x F.y i j))) ≤
      perimeter p * (arc p a k - chord p a k) := by
  rw [F.square_win a hk]
  linarith only [mul_le_mul_of_nonneg_right (arc_plus_chord p a hk)
    (sub_nonneg.mpr (chord_le_arc p a hk))]

def Frame.second : ℝ := two F.w (fun i j => K F.x F.y i j * gap i j ^ 2)

theorem Frame.moment_sum (hn : n = 2*m+1) :
    ∑ k ∈ range (m+1), ∑ a, ∑ i ∈ win a k, ∑ j ∈ win a k,
      (perimeter p)^2 * (F.w i * (F.w j * K F.x F.y i j)) =
      (perimeter p)^2 * ((F.second - 1/4) / 2) := by
  rw [window_moment hn]
  have he : F.second - 1/4 =
      two F.w (fun i j => K F.x F.y i j * gap i j ^ 2 - (1/4)*K F.x F.y i j) := by
    rw [two_sub,two_smul,F.axes.K_mass,mul_one]
    rfl
  rw [he,two,avg,sum_div,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [avg,mul_sum,sum_div,mul_sum]
  exact sum_congr rfl fun j _ => by ring

theorem Frame.deficit_sum (hn : n = 2*m+1) :
    perimeter p * (F.second - 1/4) ≤ (m:ℝ)*(m+1)*perimeter p - 2*total p := by
  have he : (perimeter p)^2 * ((F.second - 1/4) / 2) ≤
      perimeter p * ((m:ℝ)*(m+1)/2 * perimeter p - total p) := by
    rw [← F.moment_sum hn,← total_deficit hn, mul_sum]
    apply sum_le_sum
    intro k hk
    rw [mul_sum]
    exact sum_le_sum fun a _ => F.deficit_win a (by have := mem_range.mp hk; omega)
  apply le_of_mul_le_mul_left _ F.pos
  linarith only [he]

theorem Frame.second_lt (hn : n = 2*m+1) (hm : 2 ≤ m) (hh : Hard m p) :
    4*(4*(m:ℝ)-1)*F.second < (n:ℝ)*(2*(m:ℝ)-1) := by
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (n:ℝ) = 2*(m:ℝ)+1 := by exact_mod_cast hn
  unfold Hard at hh
  rw [hn'] at hh ⊢
  have ht := mul_le_mul_of_nonneg_left (F.deficit_sum hn)
    (show 0 ≤ 4*(m:ℝ)-1 by linarith only [hm'])
  apply lt_of_mul_lt_mul_left _ F.pos.le
  linarith only [ht,hh]

theorem Frame.determinant (hn : n = 2*m+1) (hm : 2 ≤ m) (hh : Hard m p) :
    DetBound m n F.η := by
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hd : 0 ≤ det F.η := mul_nonneg F.axes.lo (by linarith only [F.axes.hi])
  have ha : (n:ℝ)^2 * det F.η ≤ 8 * (1+det F.η) * F.second := F.axes.circle_bound
  have h₁ := mul_le_mul_of_nonneg_left ha (show 0 ≤ 4*(m:ℝ)-1 by linarith only [hm'])
  have h₂ := mul_lt_mul_of_pos_left (F.second_lt hn hm hh) (show 0 < 1+det F.η by positivity)
  have hN : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  unfold DetBound
  apply lt_of_mul_lt_mul_left _ hN.le
  unfold det at h₁ h₂
  linarith only [h₁,h₂]

#print axioms Frame.second_lt
#print axioms Frame.determinant
end OddCycle
