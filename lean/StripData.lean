import Polygon

/-!
# Interface between constructing a split and certifying its score

Coordinates can be translated by using the cut value c and the lower height d.
No convexity, monotonicity of the chain, or quadrilateral condition is encoded.
-/
noncomputable section
namespace Balanced

/-- A projection split of width W with either central far vertex at depth K W. -/
structure StripData {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m j : ℕ) (f : ℕ → E) (u v : E) (X Y : E →ₗ[ℝ] ℝ) (c d W K : ℝ) : Prop where
  coords : ∀ p : E, ‖p‖^2 = (X p)^2 + (Y p)^2
  width : 0 ≤ W
  capU : X u ≤ c
  capV : X v ≤ c
  farX : ∀ i : ℕ, i < m → c ≤ X (f i)
  vertU : Y u ∈ Set.Icc d (d+W)
  vertV : Y v ∈ Set.Icc d (d+W)
  farY : ∀ i : ℕ, i < m → Y (f i) ∈ Set.Icc d (d+W)
  middle : m ≤ 2*j + 2 ∧ 2*j ≤ m
  deep : K*W ≤ X (f j) - c

/-- Scalar conditions used by the two-halves argument. For m≥3 one may take
r=1/(m−1) and ρ=(β−r)/(1+β+r). Smaller values of r are also allowed. -/
structure StripBounds (m : ℕ) (K r ρ : ℝ) : Prop where
  r0 : 0 ≤ r
  r1 : r*((m:ℝ)-1) ≤ 1
  ρ0 : 0 ≤ ρ
  ρ1 : ρ ≤ 1
  ratio : beta m - r ≤ ρ*(1+beta m+r)
  atZero : 1 + ρ*Real.sqrt (K^2+1) ≤ K
  atTop : Real.sqrt 7 / 2 + ρ*(Real.sqrt (K^2+1) - Real.sqrt 3 / 2) ≤ K

/-- The precise interface supplied by the strip argument. -/
def StripTheorem (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Prop :=
  ∀ (m j : ℕ) (f : ℕ → E) (u v : E) (X Y : E →ₗ[ℝ] ℝ) (c d W K r ρ : ℝ),
    2 ≤ m → StripData m j f u v X Y c d W K → StripBounds m K r ρ →
    0 ≤ lowerSum m f u v

end Balanced
