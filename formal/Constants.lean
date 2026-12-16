import Cycle
import Mathlib.Analysis.Real.Pi.Bounds

/-! Scalar interface for the large-order proof. -/
noncomputable section
namespace OddCycle

def smallCount (m : ℕ) := (m+1)/2

def phaseCap (n : ℕ) : ℝ := Real.cos (Real.pi / (2*(n:ℝ)))

def phaseTail (m n : ℕ) : ℝ :=
  Real.sin (Real.pi * ((smallCount m - 1 : ℕ):ℝ) / (n:ℝ))

def epsilon (m n : ℕ) : ℝ :=
  Real.pi^2 * (2*(m:ℝ)-1) / (2 * (n:ℝ) * (4*(m:ℝ)-1))

/-- Scalar form of the determinant estimate; no division. -/
def DetBound (m n : ℕ) (η : ℝ) : Prop :=
  ((n:ℝ)*(4*(m:ℝ)-1) - 2*(2*(m:ℝ)-1)) * (η*(1-η)) < 2*(2*(m:ℝ)-1)

/-- Bessel and coarea in dimensionless variables. W is the vertical span
and X the larger horizontal depth of the two choices, in units of perimeter.
A is the horizontal Fourier amplitude. U is the total horizontal variation. -/
structure ScalarData (m n : ℕ) (η A U X W : ℝ) : Prop where
  nonneg : 0 ≤ η
  small : η ≤ 1/2
  determinant : DetBound m n η
  amp : 0 ≤ A
  bessel : (1-η)*(1-η-epsilon m n) ≤ (1-2*η) * A^2
  horizontal : U^2 ≤ 1-η
  vertical : (2*W)^2 ≤ η
  width : 0 ≤ W
  depth : 0 ≤ X
  level : A ≤ phaseTail m n * U + 4 * (phaseCap n - phaseTail m n) * X

def NumericTheorem : Prop :=
  ∀ (m n : ℕ) (η A U X W : ℝ), 8 ≤ m → n = 2*m+1 →
    ScalarData m n η A U X W →
    ∃ K r ρ : ℝ, Balanced.StripBounds m K r ρ ∧ K * W ≤ X

end OddCycle
