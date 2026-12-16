/-
Adapted on 16 Dec 2026 for Lean 4.24 from Tejasvi Singh Tomar's
euclidean-prices-tensors-graphs, anc/lean, 9f03cecf86ec89d913babc70d65d04c19db5d66b.
Apache License 2.0. See upstream/LICENSE. Changes described in README.md.
-/
import CapsetPaper.PartII.Maj.Plane

/-!
# Polygons in direction form (Proposition 10.4, majorization)

* `polar_angle_eq`: two polar forms of the same nonzero vector with angles less than `2π` apart
  have equal angles.
* `tri_construct`: a triangle with given side lengths on a given base (robust, degenerate cases
  included): `p e^{-iγa} + q e^{iγb} = c`, `γa, γb ≥ 0`, `γa + γb ≤ π`.
-/

section

namespace CapsetPaper.PartII.Maj

open Set

theorem polar_norm_eq {ρ ρ' γ γ' : ℝ} (hρ : 0 ≤ ρ) (hρ' : 0 ≤ ρ')
    (h : polar ρ γ = polar ρ' γ') : ρ = ρ' := by
  have := congrArg (‖·‖) h
  simpa [norm_polar hρ, norm_polar hρ'] using this

/-- Angle uniqueness for polar forms. -/
theorem polar_angle_eq {ρ ρ' γ γ' : ℝ} (hρ : 0 < ρ) (hρ' : 0 ≤ ρ')
    (h : polar ρ γ = polar ρ' γ') (hlt : |γ - γ'| < 2 * Real.pi) : γ = γ' := by
  have hrr := polar_norm_eq hρ.le hρ' h
  subst hrr
  have he : Complex.exp ((γ : ℂ) * Complex.I) = Complex.exp ((γ' : ℂ) * Complex.I) := by
    have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
    unfold polar at h
    exact mul_left_cancel₀ hρc h
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
  have hk' : γ = γ' + k * (2 * Real.pi) := by
    have := congrArg Complex.im hk
    simp at this
    linarith
  have hk0 : k = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hne
    have h2 : |γ - γ'| = |(k : ℝ)| * (2 * Real.pi) := by
      rw [hk', add_sub_cancel_left, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    have hpi := Real.pi_pos
    nlinarith
  rw [hk', hk0]; simp

/-- **Triangle construction**: sides `p` (at the start of the base) and `q` (at its end) on a base
of length `c`, turning by `γa` and `γb`. -/
theorem tri_construct {c p q : ℝ} (hc : 0 ≤ c) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h1 : c ≤ p + q) (h2 : p ≤ c + q) (h3 : q ≤ c + p) :
    ∃ γa γb : ℝ, 0 ≤ γa ∧ 0 ≤ γb ∧ γa + γb ≤ Real.pi ∧
      polar p (-γa) + polar q γb = (c : ℂ) := by
  have hpi := Real.pi_pos
  rcases eq_or_lt_of_le hc with hc0 | hcpos
  · -- `c = 0`: `p = q`, a segment forth and back
    subst hc0
    have hpq : p = q := by linarith
    subst hpq
    refine ⟨Real.pi / 2, Real.pi / 2, by positivity, by positivity, by linarith, ?_⟩
    apply Complex.ext <;> simp [polar_re, polar_im, Real.cos_neg, Real.sin_neg]
  rcases eq_or_lt_of_le hp with hp0 | hppos
  · subst hp0
    have hqc : q = c := by linarith
    subst hqc
    refine ⟨0, 0, le_refl _, le_refl _, by linarith, ?_⟩
    apply Complex.ext <;> simp [polar_re, polar_im]
  rcases eq_or_lt_of_le hq with hq0 | hqpos
  · subst hq0
    have hpc : p = c := by linarith
    subst hpc
    refine ⟨0, 0, le_refl _, le_refl _, by linarith, ?_⟩
    apply Complex.ext <;> simp [polar_re, polar_im]
  -- the generic triangle: law of cosines
  set x := (p ^ 2 + c ^ 2 - q ^ 2) / (2 * p * c) with hx
  set y := (q ^ 2 + c ^ 2 - p ^ 2) / (2 * q * c) with hy
  have hpc : 0 < 2 * p * c := by positivity
  have hqc : 0 < 2 * q * c := by positivity
  have hx1 : x ≤ 1 := by
    rw [hx, div_le_one hpc]; nlinarith [mul_nonneg (by linarith : 0 ≤ q - p + c) (by linarith : 0 ≤ q + p - c)]
  have hx2 : -1 ≤ x := by
    rw [hx, le_div_iff₀ hpc]; nlinarith [mul_nonneg (by linarith : 0 ≤ p + c - q) (by linarith : 0 ≤ p + c + q)]
  have hy1 : y ≤ 1 := by
    rw [hy, div_le_one hqc]; nlinarith [mul_nonneg (by linarith : 0 ≤ p - q + c) (by linarith : 0 ≤ p + q - c)]
  have hy2 : -1 ≤ y := by
    rw [hy, le_div_iff₀ hqc]; nlinarith [mul_nonneg (by linarith : 0 ≤ q + c - p) (by linarith : 0 ≤ q + c + p)]
  refine ⟨Real.arccos x, Real.arccos y, Real.arccos_nonneg _, Real.arccos_nonneg _, ?_, ?_⟩
  · -- `γa + γb ≤ π` since `cos γa + cos γb ≥ 0`
    have hsum : 0 ≤ x + y := by
      have : x + y = (p + q) * (c ^ 2 - (p - q) ^ 2) / (2 * p * q * c) := by
        rw [hx, hy]; field_simp; ring
      rw [this]
      apply div_nonneg _ (by positivity)
      apply mul_nonneg (by linarith)
      nlinarith [mul_nonneg (by linarith : 0 ≤ c - p + q) (by linarith : 0 ≤ c + p - q)]
    have : Real.arccos x ≤ Real.pi - Real.arccos y := by
      rw [← Real.arccos_neg]
      exact Real.arccos_le_arccos (by linarith)
    linarith
  · apply Complex.ext
    · simp only [Complex.add_re, polar_re, Real.cos_neg, Real.cos_arccos hx2 hx1,
        Real.cos_arccos hy2 hy1, Complex.ofReal_re]
      rw [hx, hy]; field_simp; ring
    · simp only [Complex.add_im, polar_im, Real.sin_neg, Real.sin_arccos, Complex.ofReal_im]
      -- `p √(1 - x²) = q √(1 - y²)`
      have hkey : p ^ 2 * (1 - x ^ 2) = q ^ 2 * (1 - y ^ 2) := by
        rw [hx, hy]; field_simp; ring
      have hpx : p * Real.sqrt (1 - x ^ 2) = Real.sqrt (p ^ 2 * (1 - x ^ 2)) := by
        rw [Real.sqrt_mul (sq_nonneg p), Real.sqrt_sq hp]
      have hqy : q * Real.sqrt (1 - y ^ 2) = Real.sqrt (q ^ 2 * (1 - y ^ 2)) := by
        rw [Real.sqrt_mul (sq_nonneg q), Real.sqrt_sq hq]
      rw [mul_neg, hpx, hqy, hkey]; ring

end CapsetPaper.PartII.Maj

end
