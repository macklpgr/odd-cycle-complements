import CapsetPaper.Metric.CAT1
import Mathlib.Tactic.Linarith

/-! Spherical triangle inequality needed for the 4.24 port of Tomar's sector construction. -/
open scoped RealInnerProductSpace
open InnerProductGeometry
namespace CapsetPaper.Geom

private theorem sNorm (A : S2) : ‖(A : E3)‖ = 1 := mem_sphere_zero_iff_norm.mp A.property

private theorem sCos (A B : S2) : Real.cos (sphDist A B) = ⟪(A : E3), (B : E3)⟫ := by
  rw [sphDist, cos_angle, sNorm A, sNorm B, one_mul, div_one]

private theorem sSin (A B : S2) :
    ‖(A : E3) - Real.cos (sphDist A B) • (B : E3)‖ = Real.sin (sphDist A B) := by
  apply (sq_eq_sq₀ (norm_nonneg _) (show 0 ≤ Real.sin (sphDist A B) from sin_angle_nonneg _ _)).mp
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, sNorm A, sNorm B,
    mul_one, sq_abs, ← sCos A B]
  nlinarith only [Real.sin_sq_add_cos_sq (sphDist A B)]

theorem unitAngleTriangle (A B C : S2) : sphDist A C ≤ sphDist A B + sphDist B C := by
  rcases le_total Real.pi (sphDist A B + sphDist B C) with h | h
  · exact le_trans (angle_le_pi _ _) h
  apply (Real.strictAntiOn_cos.le_iff_ge
    ⟨add_nonneg (angle_nonneg _ _) (angle_nonneg _ _),h⟩
    ⟨angle_nonneg _ _,angle_le_pi _ _⟩).mp
  have he : sphDist B C = sphDist C B := angle_comm _ _
  change Real.cos (sphDist A B + sphDist B C) ≤ Real.cos (sphDist A C)
  rw [he,Real.cos_add]
  have hp := abs_real_inner_le_norm
    ((A : E3) - Real.cos (sphDist A B) • (B : E3))
    ((C : E3) - Real.cos (sphDist C B) • (B : E3))
  rw [sSin A B, sSin C B, inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
    sNorm B, real_inner_comm (C : E3) (B : E3), ← sCos A C, ← sCos A B, ← sCos C B] at hp
  linarith only [(abs_le.mp hp).1]

#print axioms unitAngleTriangle
end CapsetPaper.Geom
