/-
Adapted on 16 Dec 2026 for Lean 4.24 from Tejasvi Singh Tomar's
euclidean-prices-tensors-graphs, anc/lean, 9f03cecf86ec89d913babc70d65d04c19db5d66b.
Apache License 2.0. See upstream/LICENSE. Changes described in README.md.
-/
import CapsetPaper.Metric.Proof.Angle

/-!
# The first variation formula in CAT(0) spaces

`cat0_first_variation : CAT0_first_variation` [BH, II.3.6]: for a geodesic `c` issuing from `y`
and `z ≠ y`, `d(c(t), z) = d(y, z) - t cos α + o(t)`, `α = ∠_y(c, [y, z])`.

With `D = d(y,z)`, `c' = [y, z]` and `f(t) = (d(c t, z) - D + t cos α)/t`:
* `f ≥ 0` for small `t`: the comparison angle `∠̄_y(c t, z)` is at least `α`
  (`cat0_alexAngle_le_compAngle`), so `d(c t, z)² ≥ t² + D² - 2tD cos α ≥ (D - t cos α)²`;
* `f < ε` eventually: for `κ > 0`, `d(c t, z) ≤ d(c t, c'(κt)) + D - κt` and
  `d(c t, c'(κt)) = t √(1 + κ² - 2κ cos θ_t)` with `θ_t → α` (strict angles), while
  `√(1 + κ² - 2κ cos α) - κ + cos α ≤ 1/(κ - 1)` for `κ > 1`.
-/

section

namespace CapsetPaper.Geom

open Set Filter Topology

universe u

variable {X : Type*} [MetricSpace X]

/-- The law of cosines for the comparison angle: for `x ≠ p ≠ y`,
`cos ∠̄_p(x, y) = (d(p,x)² + d(p,y)² - d(x,y)²) / (2 d(p,x) d(p,y))`. -/
theorem cos_compAngle {p x y : X} (hx : 0 < dist p x) (hy : 0 < dist p y) :
    Real.cos (compAngle p x y) =
      (dist p x ^ 2 + dist p y ^ 2 - dist x y ^ 2) / (2 * dist p x * dist p y) := by
  unfold compAngle
  have hpos : 0 < 2 * dist p x * dist p y := by positivity
  have t1 : dist x y ≤ dist p x + dist p y := by
    have := dist_triangle x p y; rw [dist_comm x p] at this; exact this
  have t2 : dist p y ≤ dist p x + dist x y := dist_triangle p x y
  have t3 : dist p x ≤ dist p y + dist x y := by
    have := dist_triangle p y x; rw [dist_comm y x] at this; exact this
  apply Real.cos_arccos
  · rw [le_div_iff₀ hpos]
    nlinarith [dist_nonneg (x := x) (y := y)]
  · rw [div_le_one hpos]
    nlinarith [dist_nonneg (x := x) (y := y)]

theorem geodPath_spec {x y : X} (h : ∃ c : ℝ → X, IsGeodesicPath c x y) :
    IsGeodesicPath (geodPath x y) x y := by
  unfold geodPath
  rw [dif_pos h]
  exact Classical.choose_spec h

/-- **First variation formula** [BH, II.3.6]. -/
theorem cat0_first_variation : CAT0_first_variation.{u} := by
  intro X _ hX y z c hc hzy
  obtain ⟨hc0, a, ha, hca⟩ := hc
  set D := dist y z with hDdef
  have hD : 0 < D := dist_pos.2 hzy.symm
  set c' := geodPath y z with hc'def
  have hc' : IsGeodesicPath c' y z := geodPath_spec (hX.1 y z)
  have hca' : ∀ s ∈ Icc (0 : ℝ) D, ∀ t ∈ Icc (0 : ℝ) D, dist (c' s) (c' t) = |s - t| := hc'.2.2
  have hc0' : c' 0 = y := hc'.1
  set α := alexAngle c c' with hα
  set C := Real.cos α with hC
  have hC1 : C ≤ 1 := Real.cos_le_one _
  have hCm1 : -1 ≤ C := Real.neg_one_le_cos _
  have hdct : ∀ t ∈ Icc (0 : ℝ) a, dist y (c t) = t :=
    fun t ht => (geodesicPath_of_from hc0 hca ht).1
  have hdct' : ∀ t ∈ Icc (0 : ℝ) D, dist y (c' t) = t :=
    fun t ht => (geodesicPath_of_from hc0' hca' ht).1
  have hc'D : c' D = z := hc'.2.1
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- choose `κ` with `1/(κ - 1) < ε/2`
  set κ := 1 + 4 / ε with hκ
  have hκ1 : 1 < κ := by rw [hκ]; linarith [div_pos (by norm_num : (0:ℝ) < 4) hε]
  have hκ0 : 0 < κ := by linarith
  -- strict angle limit along `t ↦ (t, κ t)`
  have hθ := cat0_angle_strict X hX y c c' ⟨hc0, a, ha, hca⟩ ⟨hc0', D, hD, hca'⟩
  have hpath : Tendsto (fun t : ℝ => (t, κ * t)) (𝓝[>] 0) (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) := by
    refine tendsto_id.prodMk ?_
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun t : ℝ => κ * t) (𝓝 0) (𝓝 (κ * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_pos hκ0 ht
  have hθt := hθ.comp hpath
  have hα0 : 0 ≤ α := ge_of_tendsto hθ (Filter.Eventually.of_forall fun _ => compAngle_nonneg _ _ _)
  -- `√(1 + κ² - 2κ cos θ_t) → √(1 + κ² - 2κ cos α)`
  have hsq : Tendsto (fun t : ℝ => Real.sqrt (1 + κ ^ 2 - 2 * κ *
      Real.cos (compAngle y (c t) (c' (κ * t))))) (𝓝[>] 0)
      (𝓝 (Real.sqrt (1 + κ ^ 2 - 2 * κ * C))) := by
    have h1 : Tendsto (fun t : ℝ => Real.cos (compAngle y (c t) (c' (κ * t)))) (𝓝[>] 0) (𝓝 C) :=
      (Real.continuous_cos.tendsto α).comp hθt
    exact (Real.continuous_sqrt.tendsto _).comp
      ((tendsto_const_nhds.sub (tendsto_const_nhds.mul h1)))
  -- `h(κ) ≤ 1/(κ-1) < ε/2`
  have hhκ : Real.sqrt (1 + κ ^ 2 - 2 * κ * C) - κ + C ≤ ε / 4 := by
    have hrad : (κ - C) ^ 2 ≤ 1 + κ ^ 2 - 2 * κ * C := by nlinarith
    have hκC : 0 < κ - C := by linarith
    set R := Real.sqrt (1 + κ ^ 2 - 2 * κ * C) with hR
    have hR2 : R ^ 2 = 1 + κ ^ 2 - 2 * κ * C := Real.sq_sqrt (by nlinarith)
    have hRge : κ - C ≤ R := Real.le_sqrt_of_sq_le hrad
    -- `R - (κ - C) = (1 - C²)/(R + κ - C) ≤ 1/(κ - 1)`
    have hkey : (R - (κ - C)) * (R + (κ - C)) = 1 - C ^ 2 := by nlinarith [hR2]
    have hden : 2 * (κ - 1) ≤ R + (κ - C) := by linarith
    have hκm1 : 0 < κ - 1 := by linarith
    have hle1 : 1 - C ^ 2 ≤ 1 := by nlinarith [sq_nonneg C]
    have hdiff : R - (κ - C) ≤ 1 / (2 * (κ - 1)) := by
      rw [le_div_iff₀ (by positivity)]
      have hnn : 0 ≤ R - (κ - C) := by linarith
      nlinarith [hkey, hden, hnn]
    have hκε : 1 / (2 * (κ - 1)) = ε / 8 := by
      rw [hκ]; field_simp; ring
    linarith
  have hev1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), Real.sqrt (1 + κ ^ 2 - 2 * κ *
      Real.cos (compAngle y (c t) (c' (κ * t)))) < Real.sqrt (1 + κ ^ 2 - 2 * κ * C) + ε / 2 :=
    (tendsto_order.1 hsq).2 _ (by linarith)
  -- small `t`
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 (min a (D / κ)) := by
    exact Ioo_mem_nhdsGT (lt_min ha (div_pos hD hκ0))
  filter_upwards [hev1, hsmall] with t hev ht
  have ht0 : 0 < t := ht.1
  have hta : t ≤ a := ht.2.le.trans (min_le_left _ _)
  have htD : κ * t ≤ D := by
    have := ht.2.le.trans (min_le_right _ _)
    rw [le_div_iff₀ hκ0] at this; linarith
  have htD' : t ≤ D := by nlinarith
  rw [Real.dist_eq, sub_zero]
  -- lower bound: `f t ≥ 0`
  have hlow : 0 ≤ dist (c t) z - D + t * C := by
    have hαt : α ≤ compAngle y (c t) (c' D) :=
      cat0_alexAngle_le_compAngle hX hc0 hca hc0' hca' ht0 hta hD (le_refl _)
    rw [hc'D] at hαt
    have hcos : Real.cos (compAngle y (c t) z) ≤ C := by
      exact Real.cos_le_cos_of_nonneg_of_le_pi hα0 (Real.arccos_le_pi _) hαt
    have hlaw := cos_compAngle (p := y) (x := c t) (y := z) (by rw [hdct t ⟨ht0.le, hta⟩]; exact ht0)
      (by rw [← hDdef]; exact hD)
    rw [hdct t ⟨ht0.le, hta⟩, ← hDdef] at hlaw
    rw [hlaw] at hcos
    rw [div_le_iff₀ (by positivity)] at hcos
    -- `d² ≥ t² + D² - 2tDC ≥ (D - tC)²`
    have hC2 : C ^ 2 ≤ 1 := by nlinarith
    have htC2 : t ^ 2 * C ^ 2 ≤ t ^ 2 := by nlinarith [sq_nonneg t]
    have hd2 : (D - t * C) ^ 2 ≤ dist (c t) z ^ 2 := by nlinarith [hcos, htC2]
    have htC : t * C ≤ t := by nlinarith
    have hDtC : 0 ≤ D - t * C := by linarith
    have := Real.le_sqrt_of_sq_le hd2
    rw [Real.sqrt_sq dist_nonneg] at this
    linarith
  -- upper bound: `f t < ε`
  have hup : dist (c t) z - D + t * C < ε * t := by
    have hκt : κ * t ∈ Icc (0 : ℝ) D := ⟨by positivity, htD⟩
    have htri : dist (c t) z ≤ dist (c t) (c' (κ * t)) + (D - κ * t) := by
      have h1 := dist_triangle (c t) (c' (κ * t)) z
      have h2 : dist (c' (κ * t)) z = D - κ * t := hc'.dist_end hκt
      linarith
    have hlaw := cos_compAngle (p := y) (x := c t) (y := c' (κ * t))
      (by rw [hdct t ⟨ht0.le, hta⟩]; exact ht0) (by rw [hdct' _ hκt]; positivity)
    rw [hdct t ⟨ht0.le, hta⟩, hdct' _ hκt] at hlaw
    set θ := compAngle y (c t) (c' (κ * t)) with hθdef
    have hd2 : dist (c t) (c' (κ * t)) ^ 2 = t ^ 2 * (1 + κ ^ 2 - 2 * κ * Real.cos θ) := by
      rw [hlaw]; field_simp; ring
    have hd : dist (c t) (c' (κ * t)) = t * Real.sqrt (1 + κ ^ 2 - 2 * κ * Real.cos θ) := by
      have hrad : 0 ≤ 1 + κ ^ 2 - 2 * κ * Real.cos θ := by
        have h0 := sq_nonneg (dist (c t) (c' (κ * t)))
        rw [hd2] at h0
        by_contra hneg
        push_neg at hneg
        nlinarith [mul_pos ht0 ht0]
      rw [← Real.sqrt_sq (dist_nonneg : 0 ≤ dist (c t) (c' (κ * t))), hd2,
        Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht0.le]
    rw [hd] at htri
    have : dist (c t) z - D + t * C ≤
        t * (Real.sqrt (1 + κ ^ 2 - 2 * κ * Real.cos θ) - κ + C) := by nlinarith
    calc dist (c t) z - D + t * C
        ≤ t * (Real.sqrt (1 + κ ^ 2 - 2 * κ * Real.cos θ) - κ + C) := this
      _ < t * ε := by
          apply mul_lt_mul_of_pos_left _ ht0
          linarith
      _ = ε * t := mul_comm _ _
  rw [abs_lt]
  constructor
  · have : 0 ≤ (dist (c t) z - D + t * C) / t := div_nonneg hlow ht0.le
    linarith
  · rw [div_lt_iff₀ ht0]; exact hup

end CapsetPaper.Geom

end

#print axioms CapsetPaper.Geom.cat0_first_variation
