import SmallGain

/-! # Rational certificates for both signs at every admissible edge -/
noncomputable section
namespace Balanced.Short

set_option maxHeartbeats 1200000 in
theorem row_three (i : ℕ) (hi : i+1 < 3) : row 3 i := by
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;>
    norm_num [row,K,both,budget,cost,slack,beta,comparisonB,comparisonC,tau,rho,smallR,
      min_def,max_def]

set_option maxHeartbeats 1200000 in
theorem row_four (i : ℕ) (hi : i+1 < 4) : row 4 i := by
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;>
    norm_num [row,K,both,budget,cost,slack,beta,comparisonB,comparisonC,tau,rho,smallR,
      min_def,max_def]

set_option maxHeartbeats 1200000 in
theorem row_five (i : ℕ) (hi : i+1 < 5) : row 5 i := by
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl|rfl <;>
    norm_num [row,K,both,budget,cost,slack,beta,comparisonB,comparisonC,tau,rho,smallR,
      min_def,max_def]

set_option maxHeartbeats 1200000 in
theorem row_six (i : ℕ) (hi : i+1 < 6) : row 6 i := by
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega) with rfl|rfl|rfl|rfl|rfl <;>
    norm_num [row,K,both,budget,cost,slack,beta,comparisonB,comparisonC,tau,rho,smallR,
      min_def,max_def]

set_option maxHeartbeats 1200000 in
theorem row_seven (i : ℕ) (hi : i+1 < 7) : row 7 i := by
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 by omega) with rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [row,K,both,budget,cost,slack,beta,comparisonB,comparisonC,tau,rho,smallR,
      min_def,max_def]

theorem certificate (m i : ℕ) (hm : 3 ≤ m) (hm' : m ≤ 7) (hi : i+1 < m) :
    row m i := by
  rcases (show m=3 ∨ m=4 ∨ m=5 ∨ m=6 ∨ m=7 by omega) with rfl|rfl|rfl|rfl|rfl
  · exact row_three i hi
  · exact row_four i hi
  · exact row_five i hi
  · exact row_six i hi
  · exact row_seven i hi

#print axioms certificate
end Balanced.Short
