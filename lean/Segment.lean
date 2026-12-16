import Polygon

/-!
# Mean-value comparison on a segment

Continuity on the whole segment and a derivative estimate away from the two
cap endpoints suffice. The open edge may pass through either endpoint.
-/
open Set
open scoped RealInnerProductSpace
noncomputable section
namespace Balanced

/- Each exceptional value has at most one preimage under an injective path.
   Split there if it occurs in the interior. -/
theorem skip_one {X : Type*} (p : ℝ → X) (hp : Function.Injective p)
    (z : X) (g : ℝ → ℝ) (l r : ℝ) (hlr : l ≤ r)
    (hs : ∀ a b : ℝ, l ≤ a → a ≤ b → b ≤ r →
      (∀ t ∈ Ioo a b, p t ≠ z) → g a ≤ g b) : g l ≤ g r := by
  by_cases h : ∃ t ∈ Ioo l r, p t = z
  · obtain ⟨t, ht, he⟩ := h
    have hleft := hs l t le_rfl ht.1.le ht.2.le (fun s hₛ hz =>
      hₛ.2.ne (hp (hz.trans he.symm)))
    have hright := hs t r ht.1.le ht.2.le le_rfl (fun s hₛ hz =>
      hₛ.1.ne (hp (he.trans hz.symm)))
    exact hleft.trans hright
  exact hs l r le_rfl hlr le_rfl (fun t ht hz => h ⟨t,ht,hz⟩)

theorem monotone_segment {X : Type*} (p : ℝ → X) (hp : Function.Injective p)
    (u v : X) (g : ℝ → ℝ) (hg : Continuous g)
    (hd : ∀ t ∈ Ioo (0:ℝ) 1, p t ≠ u → p t ≠ v →
      ∃ d : ℝ, HasDerivAt g d t ∧ 0 ≤ d) :
    g 0 ≤ g 1 := by
  apply skip_one p hp u g 0 1 zero_le_one
  intro a b ha hab hb hu
  apply skip_one p hp v g a b hab
  intro l r hl hlr hr hv
  rcases hlr.eq_or_lt with he|hlt
  · exact le_of_eq (congrArg g he)
  have hh : ∀ t ∈ Ioo l r, ∃ d : ℝ, HasDerivAt g d t ∧ 0 ≤ d := by
    intro t ht
    have ht' : t ∈ Ioo a b := ⟨hl.trans_lt ht.1, ht.2.trans_le hr⟩
    exact hd t ⟨ha.trans_lt ht'.1, ht'.2.trans_le hb⟩ (hu t ht') (hv t ht)
  have hh' : ∀ t ∈ Ioo l r, HasDerivAt g (deriv g t) t := by
    intro t ht
    obtain ⟨d, h, _⟩ := hh t ht
    exact h.differentiableAt.hasDerivAt
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope g _ hlt hg.continuousOn hh'
  obtain ⟨d, h, hpos⟩ := hh c hc
  rw [h.deriv] at he
  have hq : 0 ≤ (g r-g l)/(r-l) := he ▸ hpos
  apply sub_nonneg.mp
  simpa only [zero_mul] using (le_div_iff₀ (sub_pos.mpr hlt)).mp hq

section Inner
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def unitVec (x : E) : E := ‖x‖⁻¹ • x

theorem norm_unitVec {x : E} (hx : x ≠ 0) : ‖unitVec x‖ = 1 := by
  have h := (norm_pos_iff.mpr hx).ne'
  rw [unitVec, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_cancel₀ h]

theorem recover_unitVec {x : E} (hx : x ≠ 0) : ‖x‖ • unitVec x = x := by
  have h := (norm_pos_iff.mpr hx).ne'
  rw [unitVec, smul_smul, mul_inv_cancel₀ h, one_smul]

theorem unitVec_angle {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    InnerProductGeometry.angle (unitVec x) (unitVec y) = InnerProductGeometry.angle x y := by
  rw [unitVec, unitVec, InnerProductGeometry.angle_smul_left_of_pos _ _
      (inv_pos.mpr (norm_pos_iff.mpr hx)), InnerProductGeometry.angle_smul_right_of_pos _ _
      (inv_pos.mpr (norm_pos_iff.mpr hy))]

theorem norm_derivative {f : ℝ → E} {w : E} {t : ℝ}
    (hf : HasDerivAt f w t) (h₀ : f t ≠ 0) :
    HasDerivAt (fun s => ‖f s‖) ⟪unitVec (f t),w⟫ t := by
  have h := (norm_pos_iff.mpr h₀).ne'
  have hd := hf.norm_sq.sqrt (pow_ne_zero 2 h)
  simp_rw [Real.sqrt_sq (norm_nonneg _)] at hd
  rw [unitVec, real_inner_smul_left]
  convert hd using 1
  field_simp

theorem onEdge_injective {x y : E} (h : y-x ≠ 0) : Function.Injective (onEdge x y) := by
  intro s t he
  exact smul_left_injective ℝ h (add_left_cancel he)

theorem onEdge_continuous (x y : E) : Continuous (onEdge x y) :=
  continuous_const.add (continuous_id.smul continuous_const)

theorem onEdge_distance_deriv (x y z : E) (t : ℝ) (hz : onEdge x y t ≠ z) :
    HasDerivAt (fun s => dist (onEdge x y s) z) ⟪unitVec (onEdge x y t-z),y-x⟫ t := by
  have hp : HasDerivAt (onEdge x y) (y-x) t := by
    simpa only [onEdge, one_smul] using (((hasDerivAt_id' t).smul_const (y-x)).const_add x)
  simp only [dist_eq_norm]
  exact norm_derivative (hp.sub_const z) (sub_ne_zero.mpr hz)

#print axioms monotone_segment
#print axioms onEdge_distance_deriv
end Inner
end Balanced
