/-
Adapted on 16 Dec 2026 for Lean 4.24 from Tejasvi Singh Tomar's
euclidean-prices-tensors-graphs, anc/lean, 9f03cecf86ec89d913babc70d65d04c19db5d66b.
Apache License 2.0. See upstream/LICENSE. Changes described in README.md.
-/
import CapsetPaper.Metric.Proof.Cone
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Geodesics in Euclidean cones

`cone_isGeodesic`: if `Z` is `π`-geodesic with `diam Z ≤ π`, every model `K` of `C(Z)` is a
geodesic space [BH, I.5.10]:
* if `d(v,w) < π` and both radii are positive, the geodesic from `s v` to `r w` lies in the
  cone over a geodesic `σ` of `Z` from `v` to `w`, a planar sector: in polar coordinates it is
  the planar segment `P(λ) = (1-λ) s + λ r e^{iθ}`, `τ ↦ ι |P(τ/D)| σ(arg P(τ/D))`
  (`cone_sector_geodesic`);
* otherwise (`d(v,w) = π` or a radius is `0`) the path through the apex (`cone_radial_geodesic`).
-/

section

namespace CapsetPaper.Geom

open Set

universe u v

/-- The polar law of cosines in `ℂ`. -/
theorem polar_sq {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    ‖z - w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 - 2 * ‖z‖ * ‖w‖ * Real.cos (Complex.arg z - Complex.arg w) := by
  have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
  rw [Real.cos_sub, Complex.cos_arg hz, Complex.cos_arg hw, Complex.sin_arg, Complex.sin_arg]
  have e1 : ‖z - w‖ ^ 2 = (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have e2 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have e3 : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [e1, e2, e3]
  field_simp
  ring

section Cone

variable {Z : Type*} [MetricSpace Z] {K : Type*} [MetricSpace K] {ι : ℝ → Z → K}

/-- The planar segment from `s` to `r e^{iθ}`. -/
noncomputable def segPt (s r θ lam : ℝ) : ℂ :=
  ⟨(1 - lam) * s + lam * (r * Real.cos θ), lam * (r * Real.sin θ)⟩

theorem segPt_ne_zero {s r θ lam : ℝ} (hs : 0 < s) (hr : 0 < r) (hθ0 : 0 ≤ θ) (hθπ : θ < Real.pi)
    (hlam : lam ∈ Icc (0 : ℝ) 1) : segPt s r θ lam ≠ 0 := by
  intro h
  have hre : (1 - lam) * s + lam * (r * Real.cos θ) = 0 := congrArg Complex.re h
  have him : lam * (r * Real.sin θ) = 0 := congrArg Complex.im h
  rcases eq_or_lt_of_le hθ0 with h0 | hθpos
  · rw [← h0, Real.cos_zero, mul_one] at hre
    have h1 : 0 ≤ (1 - lam) * s := mul_nonneg (by linarith [hlam.2]) hs.le
    rcases eq_or_lt_of_le hlam.1 with hl | hl
    · rw [← hl] at hre; linarith
    · have := mul_pos hl hr; linarith
  · have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθpos hθπ
    rcases eq_or_lt_of_le hlam.1 with hl | hl
    · rw [← hl] at hre; linarith
    · have := mul_pos hl (mul_pos hr hsin); linarith

theorem segPt_sub (s r θ lam lam' : ℝ) :
    ‖segPt s r θ lam - segPt s r θ lam'‖ = |lam - lam'| * Real.sqrt (s ^ 2 + r ^ 2 - 2 * s * r * Real.cos θ) := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  have e : (segPt s r θ lam - segPt s r θ lam').re ^ 2 + (segPt s r θ lam - segPt s r θ lam').im ^ 2 =
      (lam - lam') ^ 2 * (s ^ 2 + r ^ 2 - 2 * s * r * Real.cos θ) := by
    simp only [segPt, Complex.sub_re, Complex.sub_im]
    linear_combination (lam - lam') ^ 2 * r ^ 2 * Real.sin_sq_add_cos_sq θ
  rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

theorem segPt_norm_sq (s r θ lam : ℝ) :
    ‖segPt s r θ lam‖ ^ 2 = ((1 - lam) * s + lam * (r * Real.cos θ)) ^ 2 + (lam * (r * Real.sin θ)) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; simp [segPt]; ring

/-- The argument of the segment point lies in `[0, θ]`. -/
theorem segPt_arg_mem {s r θ lam : ℝ} (hs : 0 < s) (hr : 0 < r) (hθ0 : 0 ≤ θ) (hθπ : θ < Real.pi)
    (hlam : lam ∈ Icc (0 : ℝ) 1) : Complex.arg (segPt s r θ lam) ∈ Icc 0 θ := by
  have hne := segPt_ne_zero hs hr hθ0 hθπ hlam
  have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθπ.le
  refine ⟨Complex.arg_nonneg_iff.2 (by simp only [segPt]; exact mul_nonneg hlam.1 (mul_nonneg hr.le hsin)), ?_⟩
  by_contra hgt
  push_neg at hgt
  -- `cos (arg P) ≥ cos θ` gives a contradiction with `arg P > θ`
  have hlt : Real.cos (Complex.arg (segPt s r θ lam)) < Real.cos θ :=
    Real.cos_lt_cos_of_nonneg_of_le_pi hθ0 (Complex.arg_le_pi _) hgt
  rw [Complex.cos_arg hne] at hlt
  have hnpos : 0 < ‖segPt s r θ lam‖ := norm_pos_iff.2 hne
  rw [div_lt_iff₀ hnpos] at hlt
  have hReP : (segPt s r θ lam).re = (1 - lam) * s + lam * (r * Real.cos θ) := rfl
  rw [hReP] at hlt
  have hN2 := segPt_norm_sq s r θ lam
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have key : ((1 - lam) * s + lam * (r * Real.cos θ)) ^ 2 -
      ‖segPt s r θ lam‖ ^ 2 * Real.cos θ ^ 2 =
      Real.sin θ ^ 2 * ((1 - lam) * s * ((1 - lam) * s + 2 * lam * r * Real.cos θ)) := by
    rw [hN2]; linear_combination (-(((1 - lam) * s + lam * (r * Real.cos θ)) ^ 2)) * hsc
  have hl1 : 0 ≤ 1 - lam := by linarith [hlam.2]
  have hls : 0 ≤ (1 - lam) * s := mul_nonneg hl1 hs.le
  rcases le_total 0 (Real.cos θ) with hc | hc
  · have hRe0 : 0 ≤ (1 - lam) * s + lam * (r * Real.cos θ) :=
      add_nonneg hls (mul_nonneg hlam.1 (mul_nonneg hr.le hc))
    have : 0 ≤ ((1 - lam) * s + lam * (r * Real.cos θ)) ^ 2 -
        ‖segPt s r θ lam‖ ^ 2 * Real.cos θ ^ 2 := by
      rw [key]
      exact mul_nonneg (sq_nonneg _) (mul_nonneg hls
        (add_nonneg hls (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hlam.1) hr.le) hc)))
    nlinarith [mul_nonneg hnpos.le hc]
  · rcases le_or_gt 0 ((1 - lam) * s + lam * (r * Real.cos θ)) with hRe0 | hRe0
    · nlinarith [mul_nonneg hnpos.le (neg_nonneg.2 hc)]
    · have h2 : (1 - lam) * s + 2 * lam * r * Real.cos θ ≤
          (1 - lam) * s + lam * (r * Real.cos θ) := by
        nlinarith [mul_nonneg hlam.1 hr.le]
      have : ((1 - lam) * s + lam * (r * Real.cos θ)) ^ 2 -
          ‖segPt s r θ lam‖ ^ 2 * Real.cos θ ^ 2 ≤ 0 := by
        rw [key]
        exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
          (mul_nonpos_of_nonneg_of_nonpos hls (by linarith))
      nlinarith [mul_nonneg hnpos.le (neg_nonneg.2 hc)]

/-- **Sector geodesic.** -/
theorem cone_sector_geodesic (hι : IsConeEmbedding ι) {v w : Z} {s r : ℝ} (hs : 0 < s)
    (hr : 0 < r) (hθπ : dist v w < Real.pi) {σ : ℝ → Z} (hσ : IsGeodesicPath σ v w) :
    ∃ c : ℝ → K, IsGeodesicPath c (ι s v) (ι r w) ∧
      ∀ τ ∈ Icc (0 : ℝ) (dist (ι s v) (ι r w)), ∃ ρ : ℝ, 0 ≤ ρ ∧
        ∃ ψ ∈ Icc (0 : ℝ) (dist v w), c τ = ι ρ (σ ψ) := by
  set θ := dist v w with hθ
  have hθ0 : 0 ≤ θ := dist_nonneg
  set D := dist (ι s v) (ι r w) with hD
  have hDform : D = Real.sqrt (s ^ 2 + r ^ 2 - 2 * s * r * Real.cos θ) := by
    rw [hD, hι s r v w hs.le hr.le, coneDist]
  rcases eq_or_lt_of_le (dist_nonneg (x := ι s v) (y := ι r w)) with hD0 | hDpos
  · have heq : ι s v = ι r w := dist_eq_zero.1 hD0.symm
    refine ⟨fun _ => ι s v, ⟨rfl, by rw [← heq], ?_⟩, ?_⟩
    · intro a ha b hb
      rw [← hD0] at ha hb
      have h1 : a = 0 := le_antisymm ha.2 ha.1
      have h2 : b = 0 := le_antisymm hb.2 hb.1
      rw [h1, h2, dist_self, sub_zero, abs_zero]
    · intro τ _
      exact ⟨s, hs.le, 0, ⟨le_refl _, hθ0⟩, by rw [hσ.1]⟩
  · let P : ℝ → ℂ := fun τ => segPt s r θ (τ / D)
    have hfrac : ∀ τ ∈ Icc (0 : ℝ) D, τ / D ∈ Icc (0 : ℝ) 1 := fun τ hτ =>
      ⟨div_nonneg hτ.1 hDpos.le, (div_le_one hDpos).2 hτ.2⟩
    refine ⟨fun τ => ι ‖P τ‖ (σ (Complex.arg (P τ))), ⟨?_, ?_, ?_⟩, ?_⟩
    · show ι ‖segPt s r θ (0 / D)‖ (σ (Complex.arg (segPt s r θ (0 / D)))) = ι s v
      have e : segPt s r θ (0 / D) = (s : ℂ) := by
        apply Complex.ext <;> simp [segPt]
      rw [e, Complex.arg_ofReal_of_nonneg hs.le, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hs, hσ.1]
    · show ι ‖segPt s r θ (D / D)‖ (σ (Complex.arg (segPt s r θ (D / D)))) = ι r w
      have e : segPt s r θ (D / D) =
          (r : ℂ) * (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I) := by
        rw [div_self hDpos.ne']
        apply Complex.ext
        · simp [segPt, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
        · simp [segPt, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
      have harg : Complex.arg ((r : ℂ) * (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I)) = θ := by
        rw [Complex.arg_real_mul _ hr]
        exact Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], hθπ.le⟩
      have hnorm : ‖(r : ℂ) * (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I)‖ = r := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, ← Complex.exp_mul_I,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      rw [e, harg, hnorm]
      show ι r (σ (dist v w)) = ι r w
      rw [hσ.2.1]
    · intro a ha b hb
      have hPa := segPt_ne_zero hs hr hθ0 hθπ (hfrac a ha)
      have hPb := segPt_ne_zero hs hr hθ0 hθπ (hfrac b hb)
      have hAa := segPt_arg_mem hs hr hθ0 hθπ (hfrac a ha)
      have hAb := segPt_arg_mem hs hr hθ0 hθπ (hfrac b hb)
      show dist (ι ‖P a‖ (σ (Complex.arg (P a)))) (ι ‖P b‖ (σ (Complex.arg (P b)))) = |a - b|
      rw [hι _ _ _ _ (norm_nonneg _) (norm_nonneg _), coneDist,
        hσ.2.2 _ hAa _ hAb, Real.cos_abs, ← polar_sq hPa hPb, Real.sqrt_sq (norm_nonneg _)]
      show ‖segPt s r θ (a / D) - segPt s r θ (b / D)‖ = |a - b|
      rw [segPt_sub, ← hDform, ← sub_div, abs_div, abs_of_pos hDpos, div_mul_cancel₀ _ hDpos.ne']
    · intro τ hτ
      exact ⟨‖P τ‖, norm_nonneg _, Complex.arg (P τ),
        segPt_arg_mem hs hr hθ0 hθπ (hfrac τ hτ), rfl⟩

/-- **Radial geodesic** (through the apex): when `d(v,w) = π` or a radius vanishes. -/
theorem cone_radial_geodesic (hι : IsConeEmbedding ι) {v w : Z} {s r : ℝ} (hs : 0 ≤ s)
    (hr : 0 ≤ r) (hcase : dist v w = Real.pi ∨ s = 0 ∨ r = 0) :
    ∃ c : ℝ → K, IsGeodesicPath c (ι s v) (ι r w) ∧
      ∀ τ, (∃ ρ : ℝ, 0 ≤ ρ ∧ c τ = ι ρ v) ∨ (∃ ρ : ℝ, 0 ≤ ρ ∧ c τ = ι ρ w) := by
  classical
  have hD : dist (ι s v) (ι r w) = s + r := by
    rw [hι s r v w hs hr, coneDist]
    rcases hcase with h | h | h
    · rw [h, Real.cos_pi, show s ^ 2 + r ^ 2 - 2 * s * r * -1 = (s + r) ^ 2 by ring,
        Real.sqrt_sq (by linarith)]
    · rw [h, show (0 : ℝ) ^ 2 + r ^ 2 - 2 * 0 * r * Real.cos (dist v w) = r ^ 2 by ring,
        Real.sqrt_sq hr, zero_add]
    · rw [h, show s ^ 2 + (0 : ℝ) ^ 2 - 2 * s * 0 * Real.cos (dist v w) = s ^ 2 by ring,
        Real.sqrt_sq hs, add_zero]
  -- distance between points on the two rays
  have hmix : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (a = 0 ∨ b = 0 ∨ dist v w = Real.pi) →
      dist (ι a v) (ι b w) = a + b := by
    intro a b ha hb hab
    rw [hι a b v w ha hb, coneDist]
    rcases hab with h | h | h
    · rw [h, show (0 : ℝ) ^ 2 + b ^ 2 - 2 * 0 * b * Real.cos (dist v w) = b ^ 2 by ring,
        Real.sqrt_sq hb, zero_add]
    · rw [h, show a ^ 2 + (0 : ℝ) ^ 2 - 2 * a * 0 * Real.cos (dist v w) = a ^ 2 by ring,
        Real.sqrt_sq ha, add_zero]
    · rw [h, Real.cos_pi, show a ^ 2 + b ^ 2 - 2 * a * b * -1 = (a + b) ^ 2 by ring,
        Real.sqrt_sq (by linarith)]
  have hsame : ∀ (u : Z) (a b : ℝ), 0 ≤ a → 0 ≤ b → dist (ι a u) (ι b u) = |a - b| := by
    intro u a b ha hb
    rw [hι a b u u ha hb, coneDist, dist_self, Real.cos_zero,
      show a ^ 2 + b ^ 2 - 2 * a * b * 1 = (a - b) ^ 2 by ring, Real.sqrt_sq_eq_abs]
  refine ⟨fun τ => if τ ≤ s then ι (s - τ) v else ι (τ - s) w, ⟨?_, ?_, ?_⟩, ?_⟩
  · show (if (0 : ℝ) ≤ s then ι (s - 0) v else ι (0 - s) w) = ι s v
    rw [if_pos hs, sub_zero]
  · show (if dist (ι s v) (ι r w) ≤ s then ι (s - dist (ι s v) (ι r w)) v
      else ι (dist (ι s v) (ι r w) - s) w) = ι r w
    rw [hD]
    by_cases hr0 : r = 0
    · rw [hr0, add_zero, if_pos (le_refl _), sub_self]
      -- both are the apex
      have := hsame v 0 0 (le_refl _) (le_refl _)
      have h2 : dist (ι 0 v) (ι 0 w) = 0 := by
        rw [hmix 0 0 (le_refl _) (le_refl _) (Or.inl rfl), add_zero]
      exact dist_eq_zero.1 h2
    · have hlt : ¬ (s + r ≤ s) := by
        have : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0); linarith
      rw [if_neg hlt, add_sub_cancel_left]
  · intro a ha b hb
    rw [hD] at ha hb
    by_cases has : a ≤ s <;> by_cases hbs : b ≤ s
    · simp only [has, hbs, ite_true]
      rw [hsame v _ _ (by linarith) (by linarith)]
      rw [show s - a - (s - b) = -(a - b) by ring, abs_neg]
    · simp only [has, hbs, ite_true, ite_false]
      push_neg at hbs
      have hcase' : s - a = 0 ∨ b - s = 0 ∨ dist v w = Real.pi := by
        rcases hcase with h | h | h
        · exact Or.inr (Or.inr h)
        · left; rw [h] at has ⊢; linarith [ha.1]
        · right; left; rw [h] at hb; linarith [hb.2]
      rw [hmix _ _ (by linarith) (by linarith) hcase', abs_of_nonpos (by linarith)]
      ring
    · simp only [has, hbs, ite_true, ite_false]
      push_neg at has
      have hcase' : a - s = 0 ∨ s - b = 0 ∨ dist v w = Real.pi := by
        rcases hcase with h | h | h
        · exact Or.inr (Or.inr h)
        · right; left; rw [h] at hbs ⊢; linarith [hb.1]
        · left; rw [h] at ha; linarith [ha.2]
      rw [dist_comm, hmix _ _ (by linarith) (by linarith) (by tauto), abs_of_nonneg (by linarith)]
      ring
    · simp only [has, hbs, ite_false]
      rw [hsame w _ _ (by push_neg at has; linarith) (by push_neg at hbs; linarith)]
      rw [show a - s - (b - s) = a - b by ring]
  · intro τ
    by_cases h : τ ≤ s
    · left; exact ⟨s - τ, by linarith, by simp only [h, ite_true]⟩
    · right
      push_neg at h
      exact ⟨τ - s, by linarith, by simp only [not_le.2 h, ite_false]⟩

/-- **Cones over `π`-geodesic spaces of diameter `≤ π` are geodesic** [BH, I.5.10]. -/
theorem cone_isGeodesic (hZg : IsDGeodesic Real.pi Z) (hZ : DiamLePi Z)
    (hι : IsEuclideanCone ι) : IsGeodesicSpace K := by
  intro p q
  obtain ⟨s, hs, v, rfl⟩ := (Set.eq_univ_iff_forall.1 hι.2) p
  obtain ⟨r, hr, w, rfl⟩ := (Set.eq_univ_iff_forall.1 hι.2) q
  by_cases hcase : dist v w = Real.pi ∨ s = 0 ∨ r = 0
  · obtain ⟨c, hc, -⟩ := cone_radial_geodesic hι.1 hs hr hcase
    exact ⟨c, hc⟩
  · push_neg at hcase
    obtain ⟨hπ, hs0, hr0⟩ := hcase
    have hlt : dist v w < Real.pi := lt_of_le_of_ne (hZ v w) hπ
    obtain ⟨σ, hσ⟩ := hZg v w hlt
    obtain ⟨c, hc, -⟩ := cone_sector_geodesic hι.1 (lt_of_le_of_ne hs (Ne.symm hs0))
      (lt_of_le_of_ne hr (Ne.symm hr0)) hlt hσ
    exact ⟨c, hc⟩

end Cone

end CapsetPaper.Geom

end

#print axioms CapsetPaper.Geom.cone_isGeodesic
#print axioms CapsetPaper.Geom.cone_sector_geodesic
