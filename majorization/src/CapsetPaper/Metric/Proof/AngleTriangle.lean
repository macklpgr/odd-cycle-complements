/-
Adapted on 16 Dec 2026 for Lean 4.24 from Tejasvi Singh Tomar's
euclidean-prices-tensors-graphs, anc/lean, 9f03cecf86ec89d913babc70d65d04c19db5d66b.
Apache License 2.0. See upstream/LICENSE. Changes described in README.md.
-/
import CapsetPaper.Metric.Proof.FirstVariation

/-!
# Alexandrov angles satisfy the triangle inequality

`alexAngle_triangle_proof : alexAngle_triangle` [BH, I.1.14], in any metric space.

If `∠(c₁,c₃) > ∠(c₁,c₂) + ∠(c₂,c₃) + 4δ`, choose small `t, u` with
`∠̄_y(c₁ t, c₃ u) > ∠(c₁,c₃) - δ`, put `φ₁ = ∠(c₁,c₂) + δ`, `φ₂ = ∠(c₂,c₃) + δ` and let
`t' = ρ` be the distance from `0` to the point of the planar segment from `(t, 0)` to
`u (cos(φ₁+φ₂), sin(φ₁+φ₂))` at angle `φ₁` (`planar_split`).  Then
`d(c₁ t, c₃ u) ≤ d(c₁ t, c₂ ρ) + d(c₂ ρ, c₃ u) < |X - X'| + |X' - X''| = |X - X''| < d(c₁ t, c₃ u)`.
-/

section

namespace CapsetPaper.Geom

open Set Filter Topology

universe u

variable {X : Type*} [MetricSpace X]

theorem compAngle_le_pi (p x y : X) : compAngle p x y ≤ Real.pi := Real.arccos_le_pi _

/-- **Planar splitting.**  For `t, u > 0`, `φ₁, φ₂ > 0`, `φ₁ + φ₂ < π`, the point at angle `φ₁` on
the segment from `(t, 0)` to `u (cos(φ₁+φ₂), sin(φ₁+φ₂))` has distance `ρ ∈ (0, max t u]` from
the origin, and splits the segment. -/
theorem planar_split {t u φ₁ φ₂ : ℝ} (ht : 0 < t) (hu : 0 < u) (h1 : 0 < φ₁) (h2 : 0 < φ₂)
    (h12 : φ₁ + φ₂ < Real.pi) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ max t u ∧
      Real.sqrt (t ^ 2 + ρ ^ 2 - 2 * t * ρ * Real.cos φ₁) +
          Real.sqrt (ρ ^ 2 + u ^ 2 - 2 * ρ * u * Real.cos φ₂) =
        Real.sqrt (t ^ 2 + u ^ 2 - 2 * t * u * Real.cos (φ₁ + φ₂)) := by
  have hs1 : 0 < Real.sin φ₁ := Real.sin_pos_of_pos_of_lt_pi h1 (by linarith)
  have hs2 : 0 < Real.sin φ₂ := Real.sin_pos_of_pos_of_lt_pi h2 (by linarith)
  have hS : 0 < Real.sin (φ₁ + φ₂) := Real.sin_pos_of_pos_of_lt_pi (by linarith) h12
  set s1 := Real.sin φ₁
  set s2 := Real.sin φ₂
  set c1 := Real.cos φ₁
  set c2 := Real.cos φ₂
  set S := Real.sin (φ₁ + φ₂)
  set C := Real.cos (φ₁ + φ₂)
  have hden : 0 < t * s1 + u * s2 := by positivity
  set den := t * s1 + u * s2 with hdendef
  set lam := t * s1 / den with hlam
  set ρ := t * u * S / den with hρ
  have hlam0 : 0 < lam := div_pos (mul_pos ht hs1) hden
  have hlam1 : lam < 1 := by rw [hlam, div_lt_one hden]; nlinarith [mul_pos hu hs2]
  have hρ0 : 0 < ρ := div_pos (by positivity) hden
  -- trigonometric identities
  have hsc1 : s1 ^ 2 + c1 ^ 2 = 1 := Real.sin_sq_add_cos_sq φ₁
  have hSC : S ^ 2 + C ^ 2 = 1 := Real.sin_sq_add_cos_sq (φ₁ + φ₂)
  have hsin2 : s2 = S * c1 - C * s1 := by
    have := Real.sin_sub (φ₁ + φ₂) φ₁
    rw [show φ₁ + φ₂ - φ₁ = φ₂ by ring] at this
    exact this
  have hcos2 : c2 = C * c1 + S * s1 := by
    have := Real.cos_sub (φ₁ + φ₂) φ₁
    rw [show φ₁ + φ₂ - φ₁ = φ₂ by ring] at this
    exact this
  -- `X' = (1 - λ) X + λ X''`
  have key : S * c1 = s2 + C * s1 := by rw [hsin2]; ring
  have hρden : ρ * den = t * u * S := div_mul_cancel₀ _ hden.ne'
  have hlamden : lam * den = t * s1 := div_mul_cancel₀ _ hden.ne'
  have hy : ρ * s1 = lam * (u * S) := by
    have h1 : ρ * s1 * den = lam * (u * S) * den := by
      rw [show ρ * s1 * den = (ρ * den) * s1 by ring, hρden,
        show lam * (u * S) * den = (lam * den) * (u * S) by ring, hlamden]
      ring
    exact mul_right_cancel₀ hden.ne' h1
  have hx : ρ * c1 = (1 - lam) * t + lam * (u * C) := by
    have h1 : ρ * c1 * den = ((1 - lam) * t + lam * (u * C)) * den := by
      have e : ((1 - lam) * t + lam * (u * C)) * den = t * den - t * (lam * den) +
          u * C * (lam * den) := by ring
      rw [e, hlamden, show ρ * c1 * den = (ρ * den) * c1 by ring, hρden, hdendef]
      linear_combination (t * u) * key
    exact mul_right_cancel₀ hden.ne' h1
  set D := Real.sqrt (t ^ 2 + u ^ 2 - 2 * t * u * C) with hD
  have hD2 : (t - u * C) ^ 2 + (u * S) ^ 2 = t ^ 2 + u ^ 2 - 2 * t * u * C := by
    linear_combination u ^ 2 * hSC
  have hDnn : 0 ≤ t ^ 2 + u ^ 2 - 2 * t * u * C := by rw [← hD2]; positivity
  have e1 : Real.sqrt (t ^ 2 + ρ ^ 2 - 2 * t * ρ * c1) = lam * D := by
    have : t ^ 2 + ρ ^ 2 - 2 * t * ρ * c1 = lam ^ 2 * (t ^ 2 + u ^ 2 - 2 * t * u * C) := by
      have k1 : t ^ 2 + ρ ^ 2 - 2 * t * ρ * c1 = (t - ρ * c1) ^ 2 + (ρ * s1) ^ 2 := by
        linear_combination (-ρ ^ 2) * hsc1
      rw [k1, hx, hy, ← hD2]; ring
    rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hlam0.le]
  have e2 : Real.sqrt (ρ ^ 2 + u ^ 2 - 2 * ρ * u * c2) = (1 - lam) * D := by
    have : ρ ^ 2 + u ^ 2 - 2 * ρ * u * c2 = (1 - lam) ^ 2 * (t ^ 2 + u ^ 2 - 2 * t * u * C) := by
      have k2 : ρ ^ 2 + u ^ 2 - 2 * ρ * u * c2 = (ρ * c1 - u * C) ^ 2 + (ρ * s1 - u * S) ^ 2 := by
        linear_combination (-ρ ^ 2) * hsc1 + (-u ^ 2) * hSC + (-2 * ρ * u) * hcos2
      rw [k2, hx, hy, ← hD2]; ring
    rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
  refine ⟨ρ, hρ0, ?_, ?_⟩
  · -- `ρ ≤ (1 - λ) t + λ u ≤ max t u`
    have hC1 : C ≤ 1 := Real.cos_le_one _
    have hnn : 0 ≤ (1 - lam) * t + lam * u :=
      add_nonneg (mul_nonneg (by linarith) ht.le) (mul_nonneg hlam0.le hu.le)
    have hρ2 : ρ ^ 2 ≤ ((1 - lam) * t + lam * u) ^ 2 := by
      have k : ρ ^ 2 = (ρ * c1) ^ 2 + (ρ * s1) ^ 2 := by linear_combination (-ρ ^ 2) * hsc1
      rw [k, hx, hy]
      have eq : ((1 - lam) * t + lam * u) ^ 2 -
          (((1 - lam) * t + lam * (u * C)) ^ 2 + (lam * (u * S)) ^ 2) =
          2 * ((1 - lam) * lam * t * u) * (1 - C) := by
        linear_combination (-(lam ^ 2 * u ^ 2)) * hSC
      have hpos : 0 ≤ 2 * ((1 - lam) * lam * t * u) * (1 - C) :=
        mul_nonneg (mul_nonneg zero_le_two (mul_nonneg (mul_nonneg (mul_nonneg (by linarith)
          hlam0.le) ht.le) hu.le)) (by linarith)
      linarith
    have hle : ρ ≤ (1 - lam) * t + lam * u := by
      have := Real.sqrt_le_sqrt hρ2
      rwa [Real.sqrt_sq hρ0.le, Real.sqrt_sq hnn] at this
    have hmax : (1 - lam) * t + lam * u ≤ max t u := by
      calc (1 - lam) * t + lam * u ≤ (1 - lam) * max t u + lam * max t u :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_left t u) (by linarith))
              (mul_le_mul_of_nonneg_left (le_max_right t u) hlam0.le)
        _ = max t u := by ring
    linarith
  · rw [e1, e2]; ring

/-- If the comparison angle is `< φ ≤ π`, the distance is below the law-of-cosines value at `φ`. -/
theorem dist_lt_of_compAngle_lt {p x y : X} (hx : 0 < dist p x) (hy : 0 < dist p y) {φ : ℝ}
    (hφ : φ ≤ Real.pi) (h : compAngle p x y < φ) :
    dist x y < Real.sqrt (dist p x ^ 2 + dist p y ^ 2 - 2 * dist p x * dist p y * Real.cos φ) := by
  have hcos : Real.cos φ < Real.cos (compAngle p x y) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (compAngle_nonneg _ _ _) hφ h
  have hlaw := cos_compAngle hx hy
  rw [hlaw, lt_div_iff₀ (mul_pos (mul_pos two_pos hx) hy)] at hcos
  apply Real.lt_sqrt_of_sq_lt
  nlinarith

/-- If the comparison angle is `> φ ≥ 0`, the distance is above the law-of-cosines value at `φ`. -/
theorem dist_gt_of_lt_compAngle {p x y : X} (hx : 0 < dist p x) (hy : 0 < dist p y) {φ : ℝ}
    (hφ : 0 ≤ φ) (h : φ < compAngle p x y) :
    Real.sqrt (dist p x ^ 2 + dist p y ^ 2 - 2 * dist p x * dist p y * Real.cos φ) < dist x y := by
  have hcos : Real.cos (compAngle p x y) < Real.cos φ :=
    Real.cos_lt_cos_of_nonneg_of_le_pi hφ (compAngle_le_pi _ _ _) h
  have hlaw := cos_compAngle hx hy
  rw [hlaw, div_lt_iff₀ (mul_pos (mul_pos two_pos hx) hy)] at hcos
  have hQ : 0 ≤ dist p x ^ 2 + dist p y ^ 2 - 2 * dist p x * dist p y * Real.cos φ := by
    have h1 : 0 ≤ 2 * dist p x * dist p y * (1 - Real.cos φ) :=
      mul_nonneg (by positivity) (by linarith [Real.cos_le_one φ])
    nlinarith [sq_nonneg (dist p x - dist p y)]
  calc Real.sqrt (dist p x ^ 2 + dist p y ^ 2 - 2 * dist p x * dist p y * Real.cos φ)
      < Real.sqrt (dist x y ^ 2) := Real.sqrt_lt_sqrt hQ (by nlinarith)
    _ = dist x y := Real.sqrt_sq dist_nonneg

/-- An eventual property in `𝓝[>] 0 ×ˢ 𝓝[>] 0` holds on a box `(0, ε)²`. -/
theorem exists_box_of_eventually {P : ℝ × ℝ → Prop}
    (h : ∀ᶠ st in 𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ), P st) :
    ∃ ε > 0, ∀ s t : ℝ, 0 < s → s < ε → 0 < t → t < ε → P (s, t) := by
  obtain ⟨pa, hpa, pb, hpb, hP⟩ := eventually_prod_iff.1 h
  obtain ⟨u₁, hu₁, h₁⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hpa
  obtain ⟨u₂, hu₂, h₂⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hpb
  refine ⟨min u₁ u₂, lt_min hu₁ hu₂, fun s t hs hs' ht ht' => ?_⟩
  exact hP (h₁ ⟨hs, lt_of_lt_of_le hs' (min_le_left _ _)⟩)
    (h₂ ⟨ht, lt_of_lt_of_le ht' (min_le_right _ _)⟩)

/-- **Alexandrov angles satisfy the triangle inequality** [BH, I.1.14]. -/
theorem alexAngle_triangle_proof : alexAngle_triangle.{u} := by
  intro X _ y c₁ c₂ c₃ h₁ h₂ h₃
  obtain ⟨h10, a₁, ha₁, hc₁⟩ := h₁
  obtain ⟨h20, a₂, ha₂, hc₂⟩ := h₂
  obtain ⟨h30, a₃, ha₃, hc₃⟩ := h₃
  set F := 𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ) with hF
  have bnd : ∀ c c' : ℝ → X,
      F.IsBoundedUnder (· ≤ ·) (fun st : ℝ × ℝ => compAngle (c 0) (c st.1) (c' st.2)) :=
    fun c c' => isBoundedUnder_of ⟨Real.pi, fun _ => compAngle_le_pi _ _ _⟩
  have cobnd : ∀ c c' : ℝ → X,
      F.IsCoboundedUnder (· ≤ ·) (fun st : ℝ × ℝ => compAngle (c 0) (c st.1) (c' st.2)) :=
    fun c c' => isCoboundedUnder_le_of_le F (fun _ => compAngle_nonneg _ _ _)
  have nonneg : ∀ c c' : ℝ → X, 0 ≤ alexAngle c c' := fun c c' =>
    le_limsup_of_frequently_le (Frequently.of_forall fun _ => compAngle_nonneg _ _ _) (bnd c c')
  have lepi : ∀ c c' : ℝ → X, alexAngle c c' ≤ Real.pi := fun c c' =>
    limsup_le_of_le (cobnd c c') (Eventually.of_forall fun _ => compAngle_le_pi _ _ _)
  by_contra hcon
  push_neg at hcon
  set A₁₂ := alexAngle c₁ c₂
  set A₂₃ := alexAngle c₂ c₃
  set A₁₃ := alexAngle c₁ c₃
  have h12 := nonneg c₁ c₂
  have h23 := nonneg c₂ c₃
  have h13 := lepi c₁ c₃
  set δ := (A₁₃ - A₁₂ - A₂₃) / 4 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  set φ₁ := A₁₂ + δ
  set φ₂ := A₂₃ + δ
  have hφ₁ : 0 < φ₁ := by linarith
  have hφ₂ : 0 < φ₂ := by linarith
  have hφ12 : φ₁ + φ₂ ≤ A₁₃ - δ := by linarith
  have hφπ : φ₁ + φ₂ < Real.pi := by linarith
  have e₁₂ : ∀ᶠ st in F, compAngle (c₁ 0) (c₁ st.1) (c₂ st.2) < φ₁ :=
    eventually_lt_of_limsup_lt (by show A₁₂ < φ₁; linarith) (bnd c₁ c₂)
  have e₂₃ : ∀ᶠ st in F, compAngle (c₂ 0) (c₂ st.1) (c₃ st.2) < φ₂ :=
    eventually_lt_of_limsup_lt (by show A₂₃ < φ₂; linarith) (bnd c₂ c₃)
  have f₁₃ : ∃ᶠ st in F, A₁₃ - δ < compAngle (c₁ 0) (c₁ st.1) (c₃ st.2) :=
    frequently_lt_of_lt_limsup (cobnd c₁ c₃) (by show A₁₃ - δ < A₁₃; linarith)
  obtain ⟨ε₁, hε₁, H₁₂⟩ := exists_box_of_eventually e₁₂
  obtain ⟨ε₂, hε₂, H₂₃⟩ := exists_box_of_eventually e₂₃
  set ε := min (min ε₁ ε₂) (min a₁ (min a₂ a₃)) with hε
  have hε0 : 0 < ε := lt_min (lt_min hε₁ hε₂) (lt_min ha₁ (lt_min ha₂ ha₃))
  have hbox : ∀ᶠ st in F, st.1 ∈ Ioo 0 ε ∧ st.2 ∈ Ioo 0 ε :=
    prod_mem_prod (Ioo_mem_nhdsGT hε0) (Ioo_mem_nhdsGT hε0)
  obtain ⟨⟨t, u⟩, hfr, ht, hu⟩ := (f₁₃.and_eventually hbox).exists
  simp only at hfr ht hu
  obtain ⟨ρ, hρ0, hρmax, hsplit⟩ := planar_split ht.1 hu.1 hφ₁ hφ₂ hφπ
  have hρε : ρ < ε := lt_of_le_of_lt hρmax (max_lt ht.2 hu.2)
  have hεle : ∀ {s : ℝ}, s < ε → s ≤ a₁ ∧ s ≤ a₂ ∧ s ≤ a₃ := fun {s} hs =>
    ⟨(hs.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le,
      (hs.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))).le,
      (hs.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))).le⟩
  have hεε₁ : ∀ {s : ℝ}, s < ε → s < ε₁ := fun {s} hs =>
    hs.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hεε₂ : ∀ {s : ℝ}, s < ε → s < ε₂ := fun {s} hs =>
    hs.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  -- distances from `y` along the geodesics
  have d₁ : dist y (c₁ t) = t := (geodesicPath_of_from h10 hc₁ ⟨ht.1.le, (hεle ht.2).1⟩).1
  have d₂ : dist y (c₂ ρ) = ρ := (geodesicPath_of_from h20 hc₂ ⟨hρ0.le, (hεle hρε).2.1⟩).1
  have d₃ : dist y (c₃ u) = u := (geodesicPath_of_from h30 hc₃ ⟨hu.1.le, (hεle hu.2).2.2⟩).1
  -- the three comparisons
  have k₁₂ := H₁₂ t ρ ht.1 (hεε₁ ht.2) hρ0 (hεε₁ hρε)
  have k₂₃ := H₂₃ ρ u hρ0 (hεε₂ hρε) hu.1 (hεε₂ hu.2)
  simp only [h10, h20] at k₁₂ k₂₃ hfr
  have l₁₂ := dist_lt_of_compAngle_lt (by rw [d₁]; exact ht.1) (by rw [d₂]; exact hρ0)
    (by linarith) k₁₂
  have l₂₃ := dist_lt_of_compAngle_lt (by rw [d₂]; exact hρ0) (by rw [d₃]; exact hu.1)
    (by linarith) k₂₃
  have l₁₃ := dist_gt_of_lt_compAngle (by rw [d₁]; exact ht.1) (by rw [d₃]; exact hu.1)
    (by linarith) hfr
  rw [d₁, d₂] at l₁₂
  rw [d₂, d₃] at l₂₃
  rw [d₁, d₃] at l₁₃
  have hmono : Real.sqrt (t ^ 2 + u ^ 2 - 2 * t * u * Real.cos (φ₁ + φ₂)) ≤
      Real.sqrt (t ^ 2 + u ^ 2 - 2 * t * u * Real.cos (A₁₃ - δ)) := by
    apply Real.sqrt_le_sqrt
    have : Real.cos (A₁₃ - δ) ≤ Real.cos (φ₁ + φ₂) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) hφ12
    nlinarith [mul_pos ht.1 hu.1]
  have htri := dist_triangle (c₁ t) (c₂ ρ) (c₃ u)
  linarith

end CapsetPaper.Geom

end

#print axioms CapsetPaper.Geom.alexAngle_triangle_proof
