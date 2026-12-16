import Polygon

/-!
# Ptolemy from a single geodesic interpolation

For the diagonal zv take the point at fraction UV/(UV+WT), where
U=d(z,u), V=d(z,p), W=d(v,u), T=d(v,p). Complete a square for the distances
to u and p. Adding the two bounds cancels their signed errors.
-/
open Set
open scoped RealInnerProductSpace
noncomputable section
namespace Balanced.Single

/-- Squared distance comparison along a segment at an arbitrary fraction. -/
def Comparison (E : Type*) [MetricSpace E] : Prop :=
  ∀ (z u : E) (t : ℝ), t ∈ Icc (0:ℝ) 1 →
    ∃ w : E, dist z w = t*dist z u ∧ dist w u = (1-t)*dist z u ∧
      ∀ p, dist p w ^ 2 ≤ (1-t)*dist p z ^ 2 + t*dist p u ^ 2 - t*(1-t)*dist z u ^ 2

theorem inner_comparison (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Comparison E := by
  intro z u t ht
  have ht' := sub_nonneg.mpr ht.2
  refine ⟨onEdge z u t,?_,?_,?_⟩
  · have he : z-onEdge z u t = t • (z-u) := by unfold onEdge; module
    rw [dist_eq_norm,dist_eq_norm,he,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
  · have he : onEdge z u t-u = (1-t) • (z-u) := by unfold onEdge; module
    rw [dist_eq_norm,dist_eq_norm,he,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht']
  · intro p
    have he : p-onEdge z u t = (1-t) • (p-z)+t • (p-u) := by unfold onEdge; module
    have hd := norm_sub_sq_real (p-z) (p-u)
    rw [show (p-z)-(p-u) = u-z by abel,norm_sub_rev u z] at hd
    simp only [dist_eq_norm,he,norm_add_sq_real,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1,
      abs_of_nonneg ht',real_inner_smul_left,real_inner_smul_right]
    rw [hd]
    exact le_of_eq (by ring)

private theorem weighted_square (x y u v L d t Q : ℝ)
    (ht : t*Q = x*u) (ht' : (1-t)*Q = y*v)
    (hd : d^2 ≤ (1-t)*x^2 + t*y^2 - t*(1-t)*L^2) :
    (Q*d)^2 ≤ (x*y)*(x*v+y*u)*Q - (x*y)*(u*v)*L^2 := by
  calc
    _ = Q^2*d^2 := mul_pow _ _ _
    _ ≤ Q^2*((1-t)*x^2 + t*y^2 - t*(1-t)*L^2) :=
      mul_le_mul_of_nonneg_left hd (sq_nonneg _)
    _ = ((1-t)*Q)*Q*x^2+(t*Q)*Q*y^2-(t*Q)*((1-t)*Q)*L^2 := by ring
    _ = _ := by rw [ht,ht']; ring

private theorem complete_square (α β Q S L d : ℝ) (ha : 0 < α)
    (h : (Q*d)^2 ≤ α*S*Q - α*β*L^2) : 2*Q*L*d ≤ S*Q + (α-β)*L^2 := by
  apply le_of_mul_le_mul_left _ ha
  linarith only [h,sq_nonneg (Q*d-α*L)]

variable {E : Type*} [MetricSpace E]

/-- Four-point Ptolemy inequality. The argument does not use completeness. -/
theorem Comparison.ptolemy (hc : Comparison E) (z u v p : E) :
    dist z v * dist p u ≤ dist z u * dist p v + dist p z * dist u v := by
  by_cases hx : z = u
  · subst u
    simp [mul_comm]
  by_cases hy : u = v
  · subst u
    simp
  by_cases hu : p = z
  · subst p
    simp [mul_comm]
  by_cases hv : p = v
  · subst p
    simp [dist_comm]
  let x := dist z u
  let y := dist u v
  let a := dist p z
  let b := dist p v
  let Q := x*a+y*b
  have h₁ : 0 < x := dist_pos.mpr hx
  have h₂ : 0 < y := dist_pos.mpr hy
  have h₃ : 0 < a := dist_pos.mpr hu
  have h₄ : 0 < b := dist_pos.mpr hv
  have hQ : 0 < Q := add_pos (mul_pos h₁ h₃) (mul_pos h₂ h₄)
  let t := x*a/Q
  have ht : t*Q=x*a := div_mul_cancel₀ _ hQ.ne'
  have ht' : (1-t)*Q=y*b := by rw [sub_mul,one_mul,ht]; unfold Q; ring
  have hI : t ∈ Icc (0:ℝ) 1 := ⟨div_nonneg (by positivity) hQ.le,
    (div_le_one hQ).2 (le_add_of_nonneg_right (by positivity))⟩
  obtain ⟨w,_,_,hw⟩ := hc z v t hI
  have hU := hw u
  rw [dist_comm u z] at hU
  have hA := weighted_square x y a b (dist z v) _ t Q ht ht' hU
  have hB := weighted_square a b x y (dist z v) _ t Q (ht.trans (mul_comm _ _))
    (ht'.trans (mul_comm _ _)) (hw p)
  have hL := complete_square _ _ _ _ _ _ (mul_pos h₁ h₂) hA
  have hR := complete_square _ _ _ _ _ _ (mul_pos h₃ h₄) hB
  have hd := mul_le_mul_of_nonneg_left (dist_triangle_right p u w)
    (mul_nonneg hQ.le (dist_nonneg (x := z) (y := v)))
  apply le_of_mul_le_mul_left _ hQ
  change Q * _ ≤ Q*(x*b+a*y)
  linarith only [hd,hL,hR]

#print axioms inner_comparison
#print axioms Comparison.ptolemy
end Balanced.Single
