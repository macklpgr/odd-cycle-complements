import Polygon

/-!
# A finite clipped-distance inequality

A point y further from u than x can be pulled radially back to the sphere of
radius d(x,u). The clipped distance to f cannot increase under this operation
if u is in its clipping ball. This proves the bound without any derivatives.
-/
open scoped RealInnerProductSpace
noncomputable section
namespace Balanced

/-- Replace the distance to f by the larger of that distance and r. -/
def clipped {X : Type*} [PseudoMetricSpace X] (f : X) (r : ℝ) (x : X) : ℝ :=
  max r (dist x f)

theorem clipped_sub_le {X : Type*} [PseudoMetricSpace X] (f : X) (r : ℝ) (x y : X) :
    clipped f r x - clipped f r y ≤ dist x y := by
  unfold clipped
  rw [sub_le_iff_le_add]
  apply max_le
  · exact (le_max_left _ _).trans (le_add_of_nonneg_left dist_nonneg)
  · exact (dist_triangle x y f).trans (add_le_add_left (le_max_right _ _) _)

section Inner
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem clipped_radial (u f y : E) (r t : ℝ) (hu : dist u f ≤ r)
    (ht : 0 ≤ t) (h1 : t ≤ 1) :
    clipped f r (onEdge u y t) ≤ clipped f r y := by
  unfold clipped
  refine max_le (le_max_left _ _) ?_
  have h' : onEdge u y t - f = (1-t) • (u-f) + t • (y-f) := by
    unfold onEdge
    module
  rw [dist_eq_norm, h']
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg ht, ← dist_eq_norm, ← dist_eq_norm]
  have hL := mul_le_mul_of_nonneg_left (hu.trans (le_max_left r (dist y f))) (sub_nonneg.mpr h1)
  have hR := mul_le_mul_of_nonneg_left (le_max_right r (dist y f)) ht
  linarith only [hL,hR]

/-- Squared tangential component after radial contraction. -/
theorem radial_identity (u x y : E) (t : ℝ) (ht : 0 ≤ t) (he : t * dist y u = dist x u) :
    dist x (onEdge u y t)^2 = t * (dist x y ^2 - (dist y u - dist x u)^2) := by
  have h₁ : x - onEdge u y t = (x-u) - t • (y-u) := by unfold onEdge; module
  have h₂ := sub_sub_sub_cancel_right x y u
  simp only [dist_eq_norm] at he ⊢
  rw [h₁, ← h₂, norm_sub_sq_real (x-u), norm_sub_sq_real (x-u), norm_smul,
    real_inner_smul_right, Real.norm_eq_abs, abs_of_nonneg ht, ← he]
  ring

/-- A one-sided Pythagorean inequality for opposing distance changes. -/
theorem clipped_pythagoras (u f x y : E) (r : ℝ) (hu : dist u f ≤ r)
    (ha : dist x u < dist y u) (hb : clipped f r y ≤ clipped f r x) :
    (dist y u - dist x u)^2 + (clipped f r x - clipped f r y)^2 ≤ dist x y^2 := by
  have hy : 0 < dist y u := dist_nonneg.trans_lt ha
  let t := dist x u / dist y u
  have ht : 0 ≤ t := div_nonneg dist_nonneg hy.le
  have h1 : t ≤ 1 := (div_le_one hy).2 ha.le
  have he : t * dist y u = dist x u := div_mul_cancel₀ _ hy.ne'
  have hz : clipped f r x - clipped f r y ≤ dist x (onEdge u y t) := by
    have hd := clipped_sub_le f r x (onEdge u y t)
    have hc := clipped_radial u f y r t hu ht h1
    linarith only [hd,hc]
  have hs := (sq_le_sq₀ (sub_nonneg.mpr hb) dist_nonneg).2 hz
  rw [radial_identity _ _ _ _ ht he] at hs
  have hr : (dist y u - dist x u)^2 ≤ dist x y^2 := by
    refine (sq_le_sq₀ (sub_nonneg.mpr ha.le) dist_nonneg).2 ?_
    rw [dist_comm x y]
    exact le_of_abs_le (abs_dist_sub_le y x u)
  linarith only [hs, mul_le_of_le_one_left (sub_nonneg.mpr hr) h1]

end Inner

theorem cap_arithmetic (a b d p q : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hp : p ≤ d) (hq : q ≤ d) (h : 0 < p → 0 < q → p^2 + q^2 ≤ d^2) :
    a*b*d + (a+b)*(a*p+b*q) ≤ (a+b)^2*d := by
  rcases le_or_gt p 0 with hp'|hp'
  · linarith only [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (add_nonneg ha hb) ha) hp',
      mul_le_mul_of_nonneg_left hq (mul_nonneg (add_nonneg ha hb) hb),
      mul_nonneg (sq_nonneg a) hd]
  rcases le_or_gt q 0 with hq'|hq'
  · linarith only [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (add_nonneg ha hb) hb) hq',
      mul_le_mul_of_nonneg_left hp (mul_nonneg (add_nonneg ha hb) ha),
      mul_nonneg (sq_nonneg b) hd]
  have hc : (a*p+b*q)^2 ≤ (a^2+b^2)*d^2 := by
    linarith only [sq_nonneg (a*q-b*p),
      mul_le_mul_of_nonneg_left (h hp' hq') (add_nonneg (sq_nonneg a) (sq_nonneg b))]
  have hh : (a+b)*(a*p+b*q) ≤ (a^2+a*b+b^2)*d := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg (a+b)), sq_nonneg (a*b*d)]
  linarith only [hh]

theorem cap_edge {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u f x y : E) (r a b : ℝ) (hu : dist u f ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a*b*dist x y + (a+b)*(a*(dist y u - dist x u) +
      b*(clipped f r x - clipped f r y)) ≤ (a+b)^2*dist x y := by
  have hp := le_of_abs_le (abs_dist_sub_le y x u)
  rw [dist_comm y x] at hp
  exact cap_arithmetic a b _ _ _ ha hb dist_nonneg hp (clipped_sub_le f r x y)
    (fun h₁ h₂ => clipped_pythagoras u f x y r hu (sub_pos.mp h₁) (sub_nonneg.mp h₂.le))

#print axioms clipped_pythagoras
#print axioms cap_edge
end Balanced
