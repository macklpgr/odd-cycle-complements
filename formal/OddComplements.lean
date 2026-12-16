import ShortSplit
import SmallPeak

/-!
# Balanced splits, a vertex inequality, and the odd cycle complement

Finite version of Tomar's Conjecture 10.6 and the planar hypothesis of
Proposition 10.4. The correspondence of the discrete energy with the
Crofton integral is proved separately in the written argument.
-/
open Finset
open scoped Fin.NatCast
noncomputable section
namespace OddCycle

theorem split_all : SplitFrom 2 := combine (Balanced.small_peak_theorem (E:=Plane))

theorem max_all : MaxFrom 2 := split_to_max le_rfl split_all

theorem mass_all : MassFrom 2 := max_to_mass le_rfl max_all

variable {m n : ℕ} [NeZero n]

/-- The stronger finite score certifies a split in the exceptional class. -/
theorem balanced_split (hm : 2 ≤ m) (hn : n = 2*m+1)
    (p : Fin n → Plane) (hp : BoundaryOrder p)
    (h : (n:ℝ) * (m:ℝ)^2 * perimeter p < (4*(m:ℝ)-1) * total p) :
    ∃ i : Fin n, 0 ≤ Balanced.lowerSum m (walk p i) (p (i+(m:Fin n))) (p (i-1)) ∧
      0 ≤ Balanced.energy m (walk p i) (p (i+(m:Fin n))) (p (i-1)) :=
  split_all m n hm hn p hp h

/-- Sum over unordered pairs, each represented in increasing index order. -/
def unordered (f : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, if i < j then f i j else 0

omit [NeZero n] in
theorem half_sum (f : Fin n → Fin n → ℝ) (hs : ∀ i j, f i j = f j i)
    (hd : ∀ i, f i i = 0) : (∑ i, ∑ j, f i j)/2 = unordered f := by
  have he (i j : Fin n) :
      f i j = (if i < j then f i j else 0) + (if j < i then f j i else 0) := by
    rcases lt_trichotomy i j with h|h|h
    · rw [if_pos h,if_neg (not_lt.mpr h.le),add_zero]
    · subst i; simp [hd]
    · rw [if_pos h,if_neg (not_lt.mpr h.le),zero_add,hs]
  have hn : ∑ i, ∑ j, f i j = unordered f + unordered f := by
    calc
      _ = ∑ i, ∑ j, ((if i < j then f i j else 0) + (if j < i then f j i else 0)) :=
        sum_congr rfl fun i _ => sum_congr rfl fun j _ => he i j
      _ = _ := by
        simp only [sum_add_distrib,unordered]
        rw [sum_comm (f:=fun i j => if j < i then f j i else 0)]
  linarith only [hn]

/-- Tomar MAX(m) with exactly the pair sum and row sum of the question. -/
theorem polygon_bound (hm : 2 ≤ m) (hn : n = 2*m+1)
    (p : Fin n → Plane) (hp : BoundaryOrder p) :
    ∃ k : Fin n, unordered (fun i j => dist (p i) (p j)) +
      ((m:ℝ)-1)*∑ j, dist (p k) (p j) ≤ (m:ℝ)^2 * ∑ i, dist (p i) (p (i+1)) := by
  obtain ⟨k,hk⟩ := max_all m n hm hn p hp
  unfold score total row perimeter length at hk
  rw [half_sum _ (fun _ _ => dist_comm _ _) (fun _ => dist_self _)] at hk
  exact ⟨k,by linarith only [hk]⟩

/-- The planar bound with an explicit probability vector in place of the supremum. -/
theorem planar_witness (hm : 2 ≤ m) (hn : n = 2*m+1)
    (p : Fin n → Plane) (hp : BoundaryOrder p) :
    ∃ μ : Fin n → ℝ, (∀ i, 0 ≤ μ i) ∧ ∑ i, μ i = 1 ∧
      unordered (fun i j => dist (p i) (p j)) - ∑ i, dist (p i) (p (i+1)) ≤
      (((m:ℝ)-1)*(2*(m:ℝ)+3)^2/(4*((m:ℝ)+1))) *
        (4 * unordered (fun i j => μ i * μ j * dist (p i) (p j))) := by
  obtain ⟨μ,hμ,h₁,hb⟩ := mass_all m n hm hn p hp
  unfold total perimeter length at hb
  rw [half_sum _ (fun _ _ => dist_comm _ _) (fun _ => dist_self _)] at hb
  refine ⟨μ,hμ,h₁,?_⟩
  have he := half_sum (fun i j => μ i * μ j * dist (p i) (p j))
    (fun i j => by dsimp only; rw [mul_comm (μ i) (μ j),dist_comm]) (fun i => by simp)
  rw [← he]
  convert hb using 2
  ring

#print axioms split_all
#print axioms max_all
#print axioms mass_all
#print axioms balanced_split
#print axioms polygon_bound
#print axioms planar_witness
end OddCycle
