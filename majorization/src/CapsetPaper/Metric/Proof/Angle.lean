/-
Adapted on 16 Dec 2026 for Lean 4.24 from Tejasvi Singh Tomar's
euclidean-prices-tensors-graphs, anc/lean, 9f03cecf86ec89d913babc70d65d04c19db5d66b.
Apache License 2.0. See upstream/LICENSE. Changes described in README.md.
-/
import CapsetPaper.Metric.Proof.CAT0Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Angles in CAT(0) spaces exist in the strict sense

* `geodesicPath_of_from`: an initial piece `[0, s]` of a geodesic issuing from `y` is a geodesic
  path from `y` to `c s`.
* `compAngle_mono_left`: in a CAT(0) space the comparison angle `∠̄_y(c(t), c'(t'))` is
  nondecreasing in `t` (Stewart's inequality on `[y, c(s)]`), and by symmetry in `t'`.
* `cat0_angle_strict : CAT0_angle_strict` [BH, II.3.1]: hence it converges, as `(t,t') → (0⁺,0⁺)`,
  to its infimum, which is the Alexandrov angle (`alexAngle_eq_sInf`).
-/

section

namespace CapsetPaper.Geom

open Set Filter Topology

universe u

variable {X : Type*} [MetricSpace X]

/-- The initial piece of a geodesic issuing from `y` is a geodesic path from `y`. -/
theorem geodesicPath_of_from {c : ℝ → X} {y : X} {a : ℝ} (hc0 : c 0 = y)
    (hca : ∀ s ∈ Icc (0 : ℝ) a, ∀ t ∈ Icc (0 : ℝ) a, dist (c s) (c t) = |s - t|) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) a) : dist y (c s) = s ∧ IsGeodesicPath c y (c s) := by
  have hd : dist y (c s) = s := by
    have := hca 0 ⟨le_refl _, hs.1.trans hs.2⟩ s hs
    rw [hc0, zero_sub, abs_neg, abs_of_nonneg hs.1] at this
    exact this
  refine ⟨hd, hc0, by rw [hd], ?_⟩
  intro u hu v hv
  rw [hd] at hu hv
  exact hca u ⟨hu.1, hu.2.trans hs.2⟩ v ⟨hv.1, hv.2.trans hs.2⟩

theorem compAngle_comm (p x y : X) : compAngle p x y = compAngle p y x := by
  unfold compAngle
  rw [dist_comm x y, add_comm (dist p x ^ 2), mul_assoc, mul_comm (dist p x), ← mul_assoc]

/-- **Monotonicity of comparison angles** in a CAT(0) space: for geodesics `c, c'` issuing from
`y` (isometric on `[0, a]`, `[0, a']`) and `0 < t ≤ s ≤ a`, `0 < t' ≤ a'`:
`∠̄_y(c t, c' t') ≤ ∠̄_y(c s, c' t')`. -/
theorem compAngle_mono_left (hX : IsCAT0 X) {y : X} {c c' : ℝ → X} {a a' : ℝ} (hc0 : c 0 = y)
    (hca : ∀ s ∈ Icc (0 : ℝ) a, ∀ t ∈ Icc (0 : ℝ) a, dist (c s) (c t) = |s - t|) (hc0' : c' 0 = y)
    (hca' : ∀ s ∈ Icc (0 : ℝ) a', ∀ t ∈ Icc (0 : ℝ) a', dist (c' s) (c' t) = |s - t|)
    {t s t' : ℝ} (ht : 0 < t) (hts : t ≤ s) (hsa : s ≤ a) (ht' : 0 < t') (ht'a : t' ≤ a') :
    compAngle y (c t) (c' t') ≤ compAngle y (c s) (c' t') := by
  have hs : 0 < s := lt_of_lt_of_le ht hts
  obtain ⟨hdt, -⟩ := geodesicPath_of_from hc0 hca (s := t) ⟨ht.le, hts.trans hsa⟩
  obtain ⟨hds, hgs⟩ := geodesicPath_of_from hc0 hca (s := s) ⟨hs.le, hsa⟩
  obtain ⟨hdt', -⟩ := geodesicPath_of_from hc0' hca' (s := t') ⟨ht'.le, ht'a⟩
  -- Stewart on `[y, c s]` at fraction `t/s`, seen from `c' t'`
  have hlam : t / s ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.le hs.le, (div_le_one hs).2 hts⟩
  have hst := cat0_stewart X hX y (c s) (c' t') c hgs (t / s) hlam
  rw [hds, show t / s * s = t by field_simp, dist_comm (c' t') y, hdt'] at hst
  unfold compAngle
  rw [hdt, hds, hdt']
  apply Real.arccos_le_arccos
  set D1 := dist (c t) (c' t')
  set D2 := dist (c s) (c' t')
  have hD1 : dist (c' t') (c t) = D1 := dist_comm _ _
  have hD2 : dist (c' t') (c s) = D2 := dist_comm _ _
  rw [hD1, hD2] at hst
  -- `s (t² + t'² - D1²) ≥ t (s² + t'² - D2²)`
  have key : t * (s ^ 2 + t' ^ 2 - D2 ^ 2) ≤ s * (t ^ 2 + t' ^ 2 - D1 ^ 2) := by
    have h := mul_le_mul_of_nonneg_left hst hs.le
    have e : s * ((1 - t / s) * t' ^ 2 + t / s * D2 ^ 2 - t / s * (1 - t / s) * s ^ 2) =
        (s - t) * t' ^ 2 + t * D2 ^ 2 - t * (s - t) * s := by field_simp
    rw [e] at h
    nlinarith [h]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [key, ht', mul_pos ht ht']

/-- Monotonicity in the second variable. -/
theorem compAngle_mono_right (hX : IsCAT0 X) {y : X} {c c' : ℝ → X} {a a' : ℝ} (hc0 : c 0 = y)
    (hca : ∀ s ∈ Icc (0 : ℝ) a, ∀ t ∈ Icc (0 : ℝ) a, dist (c s) (c t) = |s - t|) (hc0' : c' 0 = y)
    (hca' : ∀ s ∈ Icc (0 : ℝ) a', ∀ t ∈ Icc (0 : ℝ) a', dist (c' s) (c' t) = |s - t|)
    {t t' s' : ℝ} (ht : 0 < t) (hta : t ≤ a) (ht' : 0 < t') (hts' : t' ≤ s') (hs'a : s' ≤ a') :
    compAngle y (c t) (c' t') ≤ compAngle y (c t) (c' s') := by
  rw [compAngle_comm y (c t) (c' t'), compAngle_comm y (c t) (c' s')]
  exact compAngle_mono_left hX hc0' hca' hc0 hca ht' hts' hs'a ht hta

theorem compAngle_nonneg (p x y : X) : 0 ≤ compAngle p x y := Real.arccos_nonneg _

/-- **Angles exist in the strict sense in CAT(0) spaces** [BH, II.3.1]. -/
theorem cat0_angle_strict : CAT0_angle_strict.{u} := by
  intro X _ hX y c c' hc hc'
  obtain ⟨hc0, a, ha, hca⟩ := hc
  obtain ⟨hc0', a', ha', hca'⟩ := hc'
  set θ : ℝ × ℝ → ℝ := fun st => compAngle y (c st.1) (c' st.2) with hθ
  set A := θ '' (Ioc 0 a ×ˢ Ioc 0 a') with hA
  have hbdd : BddBelow A := ⟨0, by rintro _ ⟨st, -, rfl⟩; exact compAngle_nonneg _ _ _⟩
  have hne : A.Nonempty := ⟨θ (a, a'), ⟨(a, a'), ⟨⟨ha, le_refl _⟩, ⟨ha', le_refl _⟩⟩, rfl⟩⟩
  set θ₀ := sInf A with hθ₀
  have hlow : ∀ t ∈ Ioc (0 : ℝ) a, ∀ t' ∈ Ioc (0 : ℝ) a', θ₀ ≤ θ (t, t') :=
    fun t ht t' ht' => csInf_le hbdd ⟨(t, t'), ⟨ht, ht'⟩, rfl⟩
  have key : Tendsto θ (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 θ₀) := by
    rw [tendsto_order]
    refine ⟨fun b hb => ?_, fun b hb => ?_⟩
    · filter_upwards [prod_mem_prod (Ioo_mem_nhdsGT ha) (Ioo_mem_nhdsGT ha')] with st hst
      exact lt_of_lt_of_le hb (hlow st.1 ⟨hst.1.1, hst.1.2.le⟩ st.2 ⟨hst.2.1, hst.2.2.le⟩)
    · obtain ⟨_, ⟨⟨t₁, t₁'⟩, ⟨ht₁, ht₁'⟩, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne hb
      filter_upwards [prod_mem_prod (Ioo_mem_nhdsGT ht₁.1) (Ioo_mem_nhdsGT ht₁'.1)] with st hst
      have h1 : θ st ≤ θ (t₁, st.2) :=
        compAngle_mono_left hX hc0 hca hc0' hca' hst.1.1 hst.1.2.le ht₁.2 hst.2.1
          (hst.2.2.le.trans ht₁'.2)
      have h2 : θ (t₁, st.2) ≤ θ (t₁, t₁') :=
        compAngle_mono_right hX hc0 hca hc0' hca' ht₁.1 ht₁.2 hst.2.1 hst.2.2.le ht₁'.2
      exact lt_of_le_of_lt (h1.trans h2) hlt
  have hlim : alexAngle c c' = θ₀ := by
    unfold alexAngle
    rw [hc0]
    exact key.limsup_eq
  rw [hlim]
  exact key

/-- In a CAT(0) space the Alexandrov angle is at most every comparison angle along the geodesics
(it is their infimum). -/
theorem cat0_alexAngle_le_compAngle {X : Type u} [MetricSpace X] (hX : IsCAT0 X) {y : X}
    {c c' : ℝ → X} {a a' : ℝ} (hc0 : c 0 = y)
    (hca : ∀ s ∈ Icc (0 : ℝ) a, ∀ t ∈ Icc (0 : ℝ) a, dist (c s) (c t) = |s - t|) (hc0' : c' 0 = y)
    (hca' : ∀ s ∈ Icc (0 : ℝ) a', ∀ t ∈ Icc (0 : ℝ) a', dist (c' s) (c' t) = |s - t|)
    {t t' : ℝ} (ht : 0 < t) (hta : t ≤ a) (ht' : 0 < t') (hta' : t' ≤ a') :
    alexAngle c c' ≤ compAngle y (c t) (c' t') := by
  have hlim := cat0_angle_strict X hX y c c' ⟨hc0, a, lt_of_lt_of_le ht hta, hca⟩
    ⟨hc0', a', lt_of_lt_of_le ht' hta', hca'⟩
  refine le_of_tendsto hlim ?_
  filter_upwards [prod_mem_prod (Ioo_mem_nhdsGT ht) (Ioo_mem_nhdsGT ht')] with st hst
  exact (compAngle_mono_left hX hc0 hca hc0' hca' hst.1.1 hst.1.2.le hta hst.2.1
    (hst.2.2.le.trans hta')).trans
    (compAngle_mono_right hX hc0 hca hc0' hca' ht hta hst.2.1 hst.2.2.le hta')

end CapsetPaper.Geom

end

#print axioms CapsetPaper.Geom.cat0_angle_strict
#print axioms CapsetPaper.Geom.cat0_alexAngle_le_compAngle
