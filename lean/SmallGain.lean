import SmallData
import StripGain

/-!
# Both signs of the edge penalty for a short block

The comparison is affine on each side of U=V. Checking its minimum on a
rectangle reduces to two rational inequalities per edge. There is no
crossing condition on the quadrilateral.
-/
noncomputable section
namespace Balanced.Short

/-- Supremum of −a U/L when −sL ≤ U ≤ L. -/
def cost (s a : ℝ) : ℝ := max (s*a) (-a)

theorem cost_bound (s a L U : ℝ) (hL : 0 ≤ L) (hu : -s*L ≤ U) (hu' : U ≤ L) :
    -a*U ≤ cost s a * L := by
  rcases le_total 0 a with ha|ha
  · have hh : s*a ≤ cost s a := le_max_left _ _
    linarith only [mul_le_mul_of_nonneg_left hu ha,mul_le_mul_of_nonneg_right hh hL]
  · exact (mul_le_mul_of_nonneg_left hu' (neg_nonneg.mpr ha)).trans
      (mul_le_mul_of_nonneg_right (show -a ≤ cost s a from le_max_right _ _) hL)

def budget (s a b k B C t : ℝ) : Prop :=
  cost s ((a+b)*a+t-k) + cost s (-((a+b)*b+t-k*B)) ≤ (a+b)^2-a*b-k*C

theorem affine (s a b k B C t L U V : ℝ) (h : budget s a b k B C t)
    (hL : 0 ≤ L) (hu : -s*L ≤ U) (hu' : U ≤ L) (hv : -s*L ≤ V) (hv' : V ≤ L) :
    k*(C*L+U-B*V) ≤ ((a+b)^2-a*b)*L + (a+b)*(a*U-b*V) + t*(U-V) := by
  unfold budget at h
  linarith only [cost_bound s ((a+b)*a+t-k) L U hL hu hu',
    cost_bound s (-((a+b)*b+t-k*B)) L V hL hv hv',
    mul_le_mul_of_nonneg_right h hL]

def both (s a b k B C β : ℝ) : Prop :=
  budget s a b k B C (β*a*b) ∧ budget s a b k B C (-(β*a*b))

theorem signed (s a b k B C β L U V : ℝ) (h : both s a b k B C β)
    (hL : 0 ≤ L) (hu : -s*L ≤ U) (hu' : U ≤ L) (hv : -s*L ≤ V) (hv' : V ≤ L) :
    k*(C*L+U-B*V) ≤ ((a+b)^2-a*b)*L + (a+b)*(a*U-b*V) - β*a*b*|U-V| := by
  rcases le_total U V with h₀|h₀
  · rw [abs_of_nonpos (sub_nonpos.mpr h₀),mul_neg,sub_neg_eq_add]
    exact affine _ _ _ _ _ _ _ _ _ _ h.1 hL hu hu' hv hv'
  · rw [abs_of_nonneg (sub_nonneg.mpr h₀),sub_eq_add_neg _ (β*a*b*(U-V)),← neg_mul]
    exact affine _ _ _ _ _ _ _ _ _ _ h.2 hL hu hu' hv hv'

def tau (m : ℕ) : ℝ :=
  match m with
  | 3 => 25/13
  | 4 => 31/19
  | _ => 31/20

def comparisonB (m : ℕ) : ℝ := (tau m + rho m)/2
def comparisonC (m : ℕ) : ℝ := (tau m - rho m)/2

/-- Running maximum of the parabolic weight, multiplied by a fixed factor. -/
def K (m i : ℕ) : ℝ :=
  let t : ℝ := (min (i+1) (m/2) : ℕ)
  (1+2*beta m)*t*((m:ℝ)-t)/(1+rho m)

def slack (m i : ℕ) : ℝ := if i+2=m then 1/smallR m else 1

def row (m i : ℕ) : Prop :=
  0 ≤ K m i ∧ K m i ≤ K m (i+1) ∧
    both (slack m i) ((i:ℝ)+1) ((m:ℝ)-(i+1)) (K m i) (comparisonB m) (comparisonC m) (beta m)

theorem separation (m : ℕ) (hm : 3 ≤ m) (hm' : m ≤ 7) :
    1 ≤ smallR m ∧ 0 ≤ comparisonC m ∧ comparisonC m ≤ comparisonB m ∧
    (1+(comparisonB m)^2-(comparisonC m)^2)*(4*(smallR m)^2+1) ≤
      2*comparisonB m*(4*(smallR m)^2-1) := by
  rcases (show m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 by omega) with rfl|rfl|rfl|rfl|rfl <;>
    norm_num [smallR,comparisonB,comparisonC,tau,rho]

#print axioms signed
#print axioms separation
end Balanced.Short
