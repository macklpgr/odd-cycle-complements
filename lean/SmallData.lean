import PeakData

/-!
# Parameters for the projection proof, 3 ≤ m ≤ 7
-/
noncomputable section
namespace Balanced

def smallR (m : ℕ) : ℝ :=
  match m with
  | 3 => 1
  | 4 => 5/4
  | 5 => 10/7
  | 6 => 3/2
  | 7 => 8/5
  | _ => 1

def rho (m : ℕ) : ℝ :=
  ((m:ℝ)^2-3*m+1)/(2*(m:ℝ)^2-2*m+1)

/-- The geometric interface for the short chains, with a rightmost peak. -/
def SmallPeakTheorem (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Prop :=
  ∀ (m j : ℕ) (f : ℕ → E) (u v : E) (X Y : E →ₗ[ℝ] ℝ) (c d W : ℝ),
    3 ≤ m → m ≤ 7 → PeakData m j f u v X Y c d W (smallR m) → c < X (f j) →
    (∀ i, i < m → X (f i) ≤ X (f j)) →
    W + rho m * Real.sqrt ((X (f j)-c)^2+(W-min (Y (f j)-d) (d+W-Y (f j)))^2) ≤
      Real.sqrt ((X (f j)-c)^2+(min (Y (f j)-d) (d+W-Y (f j)))^2) →
    0 ≤ lowerSum m f u v

end Balanced
