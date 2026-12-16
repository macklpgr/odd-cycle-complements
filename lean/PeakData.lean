import StripData

/-! # Projection split with one arbitrarily located deep far vertex -/
noncomputable section
namespace Balanced

/-- A projection strip containing a far vertex at depth at least KW. -/
structure PeakData {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m j : ℕ) (f : ℕ → E) (u v : E) (X Y : E →ₗ[ℝ] ℝ) (c d W K : ℝ) : Prop where
  coords : ∀ p : E, ‖p‖^2 = (X p)^2 + (Y p)^2
  width : 0 ≤ W
  capU : X u ≤ c
  capV : X v ≤ c
  farX : ∀ i : ℕ, i < m → c ≤ X (f i)
  vertU : Y u ∈ Set.Icc d (d+W)
  vertV : Y v ∈ Set.Icc d (d+W)
  farY : ∀ i : ℕ, i < m → Y (f i) ∈ Set.Icc d (d+W)
  peak : j < m
  deep : K*W ≤ X (f j) - c

def PeakTheorem (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Prop :=
  ∀ (m j : ℕ) (f : ℕ → E) (u v : E) (X Y : E →ₗ[ℝ] ℝ) (c d W K r ρ : ℝ),
    2 ≤ m → PeakData m j f u v X Y c d W K → StripBounds m K r ρ → ρ ≤ 1/2 →
    0 ≤ lowerSum m f u v

end Balanced
