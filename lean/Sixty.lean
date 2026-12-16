import Balance
import FarEdge

/-!
# A sufficient angle for a fixed split

The theorem is purely metric. There is no convexity assumption and no restriction
on the dimension. No existence theorem for the split is used or asserted here.
-/
noncomputable section
namespace Balanced
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Both finite score inequalities and the sufficient angle test. -/
theorem split_theorem : SplitTheorem E := by
  intro m f q hm
  have hm' : 0 < m := by omega
  exact ⟨lowerSum_le_energy m f (q 0) (q m), energy_le_max m hm' f q,
    lowerSum_nonneg m hm' f (q 0) (q m)⟩

/-- A split viewed at angles at most π/3 has a nonnegative cap endpoint score.
Angles are required at all open-edge points distinct from both cap endpoints. -/
theorem sixty (m : ℕ) (f q : ℕ → E) (hm : 2 ≤ m)
    (hang : farSixty m f (q 0) (q m)) :
    0 ≤ energy m f (q 0) (q m) ∧
    0 ≤ max (score m f q (q 0)) (score m f q (q m)) := by
  obtain ⟨h₁, h₂, h₃⟩ := split_theorem (E := E) m f q hm
  have he := (h₃ hang).trans h₁
  exact ⟨he, he.trans h₂⟩

/-- The more general signed-distance test is a finite calculation. -/
theorem finite_test (m : ℕ) (f q : ℕ → E) (hm : 2 ≤ m)
    (hl : 0 ≤ lowerSum m f (q 0) (q m)) :
    0 ≤ energy m f (q 0) (q m) ∧
    0 ≤ max (score m f q (q 0)) (score m f q (q m)) := by
  obtain ⟨h₁, h₂, _⟩ := split_theorem (E := E) m f q hm
  exact ⟨hl.trans h₁, (hl.trans h₁).trans h₂⟩

#print axioms split_theorem
#print axioms sixty
#print axioms finite_test
end Balanced
