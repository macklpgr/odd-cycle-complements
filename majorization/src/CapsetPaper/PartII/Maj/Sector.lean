/-
Adapted on 16 Dec 2026 for Lean 4.24 from Tejasvi Singh Tomar's
euclidean-prices-tensors-graphs, anc/lean, 9f03cecf86ec89d913babc70d65d04c19db5d66b.
Apache License 2.0. See upstream/LICENSE. Changes described in README.md.
-/
import CapsetPaper.PartII.Maj.Trunc
import CapsetPaper.PartII.Maj.Plane

/-!
# The merge geometry at a reflex vertex (Proposition 10.4, majorization)

Polar coordinates `(ρ, φ)` around the apex `A`, with `φ` in an interval of length `≤ 2π`, are points
of the sector cone `K` (`sectorCone`), at distance
`kd ρ φ ρ' φ' = √(ρ² + ρ'² - 2ρρ' cos (min |φ - φ'| π))`.  This is the planar distance when
`|φ - φ'| ≤ π` and `ρ + ρ'` (through the apex) when `|φ - φ'| ≥ π`.  The radial path through the
apex and the planar segments inside a sub-sector of angle `≤ π` are geodesics of `K`.
-/

section

namespace CapsetPaper.PartII.Maj

open Set Geom

/-- The cone distance for polar data. -/
noncomputable def kd (ρ φ ρ' φ' : ℝ) : ℝ :=
  Real.sqrt (ρ ^ 2 + ρ' ^ 2 - 2 * ρ * ρ' * Real.cos (min |φ - φ'| Real.pi))

theorem kd_planar {ρ φ ρ' φ' : ℝ} (h : |φ - φ'| ≤ Real.pi) :
    kd ρ φ ρ' φ' = ‖polar ρ φ - polar ρ' φ'‖ := by
  unfold kd
  rw [min_eq_left h, Real.cos_abs, ← norm_sub_polar_sq, Real.sqrt_sq (norm_nonneg _)]

theorem kd_apex {ρ φ ρ' φ' : ℝ} (hρ : 0 ≤ ρ) (hρ' : 0 ≤ ρ') (h : Real.pi ≤ |φ - φ'|) :
    kd ρ φ ρ' φ' = ρ + ρ' := by
  unfold kd
  rw [min_eq_right h, Real.cos_pi,
    show ρ ^ 2 + ρ' ^ 2 - 2 * ρ * ρ' * -1 = (ρ + ρ') ^ 2 by ring, Real.sqrt_sq (by linarith)]

theorem kd_same {ρ ρ' φ : ℝ} : kd ρ φ ρ' φ = |ρ - ρ'| := by
  unfold kd
  rw [sub_self, abs_zero, min_eq_left Real.pi_pos.le, Real.cos_zero,
    show ρ ^ 2 + ρ' ^ 2 - 2 * ρ * ρ' * 1 = (ρ - ρ') ^ 2 by ring, Real.sqrt_sq_eq_abs]

theorem kd_zero_left {ρ' φ φ' : ℝ} (hρ' : 0 ≤ ρ') : kd 0 φ ρ' φ' = ρ' := by
  unfold kd
  rw [show (0 : ℝ) ^ 2 + ρ' ^ 2 - 2 * 0 * ρ' * Real.cos (min |φ - φ'| Real.pi) = ρ' ^ 2 by ring,
    Real.sqrt_sq hρ']

section ConeK

variable {K : Type} [MetricSpace K] {ι : ℝ → TruncI → K}

/-- The cone point with polar data `(ρ, φ)`, angles measured from `β0`. -/
noncomputable def kpt (ι : ℝ → TruncI → K) (β0 ρ φ : ℝ) : K := ι ρ (toTI (φ - β0))

theorem dist_kpt (hι : IsConeEmbedding ι) {β0 ρ ρ' φ φ' : ℝ} (hρ : 0 ≤ ρ) (hρ' : 0 ≤ ρ')
    (hφ : φ - β0 ∈ Icc 0 (2 * Real.pi)) (hφ' : φ' - β0 ∈ Icc 0 (2 * Real.pi)) :
    dist (kpt ι β0 ρ φ) (kpt ι β0 ρ' φ') = kd ρ φ ρ' φ' := by
  unfold kpt
  rw [hι ρ ρ' _ _ hρ hρ', coneDist, truncI_dist, toTI_val, toTI_val, clampI_of_mem hφ,
    clampI_of_mem hφ', show φ - β0 - (φ' - β0) = φ - φ' by ring]
  rfl

theorem kpt_eq_of_kd (hι : IsConeEmbedding ι) {β0 ρ ρ' φ φ' : ℝ} (hρ : 0 ≤ ρ) (hρ' : 0 ≤ ρ')
    (hφ : φ - β0 ∈ Icc 0 (2 * Real.pi)) (hφ' : φ' - β0 ∈ Icc 0 (2 * Real.pi))
    (h : kd ρ φ ρ' φ' = 0) : kpt ι β0 ρ φ = kpt ι β0 ρ' φ' :=
  dist_eq_zero.1 ((dist_kpt hι hρ hρ' hφ hφ').trans h)

/-- Same planar point, angles within `π`: same cone point. -/
theorem kpt_eq_of_polar (hι : IsConeEmbedding ι) {β0 ρ ρ' φ φ' : ℝ} (hρ : 0 ≤ ρ) (hρ' : 0 ≤ ρ')
    (hφ : φ - β0 ∈ Icc 0 (2 * Real.pi)) (hφ' : φ' - β0 ∈ Icc 0 (2 * Real.pi))
    (hπ : |φ - φ'| ≤ Real.pi) (he : polar ρ φ = polar ρ' φ') : kpt ι β0 ρ φ = kpt ι β0 ρ' φ' :=
  kpt_eq_of_kd hι hρ hρ' hφ hφ' (by rw [kd_planar hπ, he, sub_self, norm_zero])

theorem kpt_zero (hι : IsConeEmbedding ι) {β0 φ φ' : ℝ} (hφ : φ - β0 ∈ Icc 0 (2 * Real.pi))
    (hφ' : φ' - β0 ∈ Icc 0 (2 * Real.pi)) : kpt ι β0 0 φ = kpt ι β0 0 φ' :=
  kpt_eq_of_kd hι (le_refl _) (le_refl _) hφ hφ' (kd_zero_left (le_refl _))

/-! ### The radial path through the apex -/

/-- From `(ℓ1, φ1)` through the apex to `(·, φ0)`. -/
noncomputable def radPath (ι : ℝ → TruncI → K) (β0 ℓ1 φ1 φ0 : ℝ) (t : ℝ) : K :=
  if t ≤ ℓ1 then kpt ι β0 (ℓ1 - t) φ1 else kpt ι β0 (t - ℓ1) φ0

theorem radPath_right (hι : IsConeEmbedding ι) {β0 ℓ1 φ1 φ0 s : ℝ} (hs : 0 ≤ s)
    (hφ1 : φ1 - β0 ∈ Icc 0 (2 * Real.pi)) (hφ0 : φ0 - β0 ∈ Icc 0 (2 * Real.pi)) :
    radPath ι β0 ℓ1 φ1 φ0 (ℓ1 + s) = kpt ι β0 s φ0 := by
  unfold radPath
  split_ifs with h
  · have hs0 : s = 0 := by linarith
    subst hs0
    rw [add_zero, sub_self]
    exact kpt_zero hι hφ1 hφ0
  · rw [add_sub_cancel_left]

omit [MetricSpace K] in
theorem radPath_left {β0 ℓ1 φ1 φ0 t : ℝ} (ht : t ≤ ℓ1) :
    radPath ι β0 ℓ1 φ1 φ0 t = kpt ι β0 (ℓ1 - t) φ1 := by
  unfold radPath; rw [if_pos ht]

/-- The radial path is a geodesic when the angle at the apex is `≥ π`. -/
theorem radPath_geod (hι : IsConeEmbedding ι) {β0 ℓ1 p φ1 φ0 : ℝ} (hℓ1 : 0 ≤ ℓ1) (hp : 0 ≤ p)
    (hφ1 : φ1 - β0 ∈ Icc 0 (2 * Real.pi)) (hφ0 : φ0 - β0 ∈ Icc 0 (2 * Real.pi))
    (hπ : Real.pi ≤ |φ1 - φ0|) :
    IsGeodesicPath (radPath ι β0 ℓ1 φ1 φ0) (kpt ι β0 ℓ1 φ1) (kpt ι β0 p φ0) := by
  have hd : dist (kpt ι β0 ℓ1 φ1) (kpt ι β0 p φ0) = ℓ1 + p := by
    rw [dist_kpt hι hℓ1 hp hφ1 hφ0, kd_apex hℓ1 hp hπ]
  have hπ' : Real.pi ≤ |φ0 - φ1| := by rwa [abs_sub_comm]
  refine ⟨by rw [radPath_left hℓ1, sub_zero], ?_, ?_⟩
  · rw [hd, radPath_right hι hp hφ1 hφ0]
  · rw [hd]
    intro s hs t ht
    unfold radPath
    split_ifs with h1 h2 h2
    · rw [dist_kpt hι (by linarith) (by linarith) hφ1 hφ1, kd_same]
      rw [show ℓ1 - s - (ℓ1 - t) = -(s - t) by ring, abs_neg]
    · rw [dist_kpt hι (by linarith) (by linarith) hφ1 hφ0, kd_apex (by linarith) (by linarith) hπ]
      rw [abs_of_nonpos (by linarith)]; ring
    · rw [dist_kpt hι (by linarith) (by linarith) hφ0 hφ1, kd_apex (by linarith) (by linarith) hπ']
      rw [abs_of_nonneg (by linarith)]; ring
    · rw [dist_kpt hι (by linarith) (by linarith) hφ0 hφ0, kd_same]
      rw [show s - ℓ1 - (t - ℓ1) = s - t by ring]

/-! ### Segments inside a sub-sector -/

theorem seg_polar_ex {p q α β : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hab : α ≤ β)
    (hπ : β - α ≤ Real.pi) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ∃ x : ℝ × ℝ, 0 ≤ x.1 ∧ x.2 ∈ Icc α β ∧
      polar p α + τ * (polar q β - polar p α) = polar x.1 x.2 := by
  obtain ⟨ρ, γ, hρ, hγ, he⟩ := dir_between2 hab hπ (mul_nonneg (sub_nonneg.2 hτ.2) hp)
    (mul_nonneg hτ.1 hq)
  refine ⟨(ρ, γ), hρ, hγ, ?_⟩
  rw [← he]
  simp only [polar]
  push_cast
  ring

/-- Polar data of the point at parameter `τ` of the segment from `polar p α` to `polar q β`. -/
noncomputable def segPol (p q α β τ : ℝ) : ℝ × ℝ :=
  if h : 0 ≤ p ∧ 0 ≤ q ∧ α ≤ β ∧ β - α ≤ Real.pi ∧ τ ∈ Icc (0 : ℝ) 1 then
    Classical.choose (seg_polar_ex h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)
  else (0, α)

theorem segPol_spec {p q α β τ : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hab : α ≤ β)
    (hπ : β - α ≤ Real.pi) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    0 ≤ (segPol p q α β τ).1 ∧ (segPol p q α β τ).2 ∈ Icc α β ∧
      polar p α + τ * (polar q β - polar p α) =
        polar (segPol p q α β τ).1 (segPol p q α β τ).2 := by
  unfold segPol
  rw [dif_pos ⟨hp, hq, hab, hπ, hτ⟩]
  exact Classical.choose_spec (seg_polar_ex hp hq hab hπ hτ)

/-- The segment path, parametrized by arc length `t ∈ [0, L]`, `L = ‖polar p α - polar q β‖`. -/
noncomputable def segPath (ι : ℝ → TruncI → K) (β0 p q α β : ℝ) (t : ℝ) : K :=
  kpt ι β0 (segPol p q α β (t / ‖polar p α - polar q β‖)).1
    (segPol p q α β (t / ‖polar p α - polar q β‖)).2

theorem segPath_at (hι : IsConeEmbedding ι) {β0 p q α β τ : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hab : α ≤ β) (hπ : β - α ≤ Real.pi) (hα : α - β0 ∈ Icc 0 (2 * Real.pi))
    (hβ : β - β0 ∈ Icc 0 (2 * Real.pi)) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ∃ ρ φ, 0 ≤ ρ ∧ φ ∈ Icc α β ∧
      polar p α + τ * (polar q β - polar p α) = polar ρ φ ∧
      segPath ι β0 p q α β (τ * ‖polar p α - polar q β‖) = kpt ι β0 ρ φ := by
  rcases eq_or_lt_of_le (norm_nonneg (polar p α - polar q β)) with h0 | hpos
  · -- degenerate segment: the endpoints coincide
    have he : polar p α = polar q β := by
      have := h0.symm; rw [norm_eq_zero, sub_eq_zero] at this; exact this
    obtain ⟨h1, h2, h3⟩ := segPol_spec (τ := 0) hp hq hab hπ ⟨le_refl _, zero_le_one⟩
    refine ⟨p, α, hp, ⟨le_refl _, hab⟩, by rw [he, sub_self, mul_zero, add_zero], ?_⟩
    unfold segPath
    rw [← h0, mul_zero, zero_div]
    rw [Complex.ofReal_zero, zero_mul, add_zero] at h3
    exact kpt_eq_of_polar hι h1 hp ⟨by linarith [h2.1, hα.1], by linarith [h2.2, hβ.2]⟩ hα
      (by rw [abs_le]; constructor <;> linarith [h2.1, h2.2]) h3.symm
  · obtain ⟨h1, h2, h3⟩ := segPol_spec hp hq hab hπ hτ
    refine ⟨_, _, h1, h2, h3, ?_⟩
    unfold segPath
    rw [mul_div_cancel_right₀ _ hpos.ne']

theorem segPath_geod (hι : IsConeEmbedding ι) {β0 p q α β : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hab : α ≤ β) (hπ : β - α ≤ Real.pi) (hα : α - β0 ∈ Icc 0 (2 * Real.pi))
    (hβ : β - β0 ∈ Icc 0 (2 * Real.pi)) :
    IsGeodesicPath (segPath ι β0 p q α β) (kpt ι β0 p α) (kpt ι β0 q β) := by
  have hd : dist (kpt ι β0 p α) (kpt ι β0 q β) = ‖polar p α - polar q β‖ := by
    rw [dist_kpt hι hp hq hα hβ, kd_planar (by rw [abs_le]; constructor <;> linarith)]
  have hrng : ∀ φ ∈ Icc α β, φ - β0 ∈ Icc 0 (2 * Real.pi) := fun φ hφ =>
    ⟨by linarith [hφ.1, hα.1], by linarith [hφ.2, hβ.2]⟩
  have hpt := fun τ (hτ : τ ∈ Icc (0 : ℝ) 1) => segPath_at hι hp hq hab hπ hα hβ hτ
  have hstart : segPath ι β0 p q α β 0 = kpt ι β0 p α := by
    obtain ⟨ρ, φ, hρ, hφ, hpol, hseg⟩ := hpt 0 ⟨le_refl _, zero_le_one⟩
    rw [zero_mul] at hseg
    rw [hseg]
    rw [Complex.ofReal_zero, zero_mul, add_zero] at hpol
    exact kpt_eq_of_polar hι hρ hp (hrng φ hφ) hα
      (by rw [abs_le]; constructor <;> linarith [hφ.1, hφ.2]) hpol.symm
  have hend : segPath ι β0 p q α β ‖polar p α - polar q β‖ = kpt ι β0 q β := by
    obtain ⟨ρ, φ, hρ, hφ, hpol, hseg⟩ := hpt 1 ⟨zero_le_one, le_refl _⟩
    rw [one_mul] at hseg
    rw [hseg]
    rw [Complex.ofReal_one, one_mul, add_sub_cancel] at hpol
    exact kpt_eq_of_polar hι hρ hq (hrng φ hφ) hβ
      (by rw [abs_le]; constructor <;> linarith [hφ.1, hφ.2]) hpol.symm
  refine ⟨hstart, by rw [hd]; exact hend, ?_⟩
  rw [hd]
  intro s hs t ht
  rcases eq_or_lt_of_le (norm_nonneg (polar p α - polar q β)) with h0 | hpos
  · have hs0 : s = 0 := le_antisymm (h0 ▸ hs.2) hs.1
    have ht0 : t = 0 := le_antisymm (h0 ▸ ht.2) ht.1
    rw [hs0, ht0, dist_self, sub_self, abs_zero]
  · set L := ‖polar p α - polar q β‖ with hL
    have hpt' : ∀ t ∈ Icc (0 : ℝ) L, ∃ ρ φ, 0 ≤ ρ ∧ φ ∈ Icc α β ∧
        polar p α + ((t / L : ℝ) : ℂ) * (polar q β - polar p α) = polar ρ φ ∧
        segPath ι β0 p q α β t = kpt ι β0 ρ φ := by
      intro t ht
      have hτ : t / L ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg ht.1 hpos.le, (div_le_one hpos).2 ht.2⟩
      obtain ⟨ρ, φ, hρ, hφ, hpol, hseg⟩ := hpt (t / L) hτ
      refine ⟨ρ, φ, hρ, hφ, hpol, ?_⟩
      rw [← hseg, div_mul_cancel₀ _ hpos.ne']
    obtain ⟨ρ, φ, hρ, hφ, hpol, hseg⟩ := hpt' s hs
    obtain ⟨ρ', φ', hρ', hφ', hpol', hseg'⟩ := hpt' t ht
    rw [hseg, hseg', dist_kpt hι hρ hρ' (hrng φ hφ) (hrng φ' hφ'),
      kd_planar (by rw [abs_le]; constructor <;> linarith [hφ.1, hφ.2, hφ'.1, hφ'.2]),
      ← hpol, ← hpol']
    have : polar p α + ((s / L : ℝ) : ℂ) * (polar q β - polar p α) -
        (polar p α + ((t / L : ℝ) : ℂ) * (polar q β - polar p α)) =
        (((s - t) / L : ℝ) : ℂ) * (polar q β - polar p α) := by push_cast; ring
    rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hpos,
      norm_sub_rev, ← hL, div_mul_cancel₀ _ hpos.ne']

end ConeK

/-! ### The merge at a reflex vertex -/

/-- The reflex configuration at the apex `A` (merge at the end `a`): `Z = A + pL e^{i tL}`,
`B = A + c e^{i tw}`, `A1 = A - ℓ1 e^{i θ1}`, `B - Z = pR e^{i tR}`, `B - A1 = c' e^{i tw'}`, and the
new triangle `Z' = A1 + (ℓ1 + pL) e^{i tL'}`, `B - Z' = pR e^{i tR'}`. -/
structure ReflexCfg where
  A : ℂ
  ℓ1 : ℝ
  pL : ℝ
  c : ℝ
  pR : ℝ
  c' : ℝ
  θ1 : ℝ
  tL : ℝ
  tw : ℝ
  tR : ℝ
  tw' : ℝ
  tL' : ℝ
  tR' : ℝ
  hℓ1 : 0 ≤ ℓ1
  hpL : 0 ≤ pL
  hc : 0 ≤ c
  hpR : 0 ≤ pR
  hc' : 0 ≤ c'
  hrefl : tL ≤ θ1
  hθw : θ1 ≤ tw
  hwθ : tw ≤ θ1 + Real.pi
  hLw : tL ≤ tw
  hwL : tw - tL ≤ Real.pi
  hwR : tw ≤ tR
  hRL : tR - tL ≤ Real.pi
  hw'1 : θ1 ≤ tw'
  hw'2 : tw' ≤ tw
  hT : polar pL tL + polar pR tR = polar c tw
  hchord : polar ℓ1 θ1 + polar c tw = polar c' tw'
  hT' : polar (ℓ1 + pL) tL' + polar pR tR' = polar c' tw'

namespace ReflexCfg

variable (R : ReflexCfg)

/-- `B`. -/
noncomputable def Bp : ℂ := R.A + polar R.c R.tw
/-- `A1`. -/
noncomputable def A1p : ℂ := R.A - polar R.ℓ1 R.θ1
/-- `Z'`. -/
noncomputable def Z'p : ℂ := R.A1p + polar (R.ℓ1 + R.pL) R.tL'

/-- **The merge facts** F3 (T-points move apart) and F2 (window paths from the chord). -/
theorem main :
    (∀ s ∈ Icc 0 R.pL, ∀ s' ∈ Icc 0 R.pR,
      ‖(R.A + polar s R.tL) - (R.Bp - polar s' R.tR)‖ ≤
        ‖(R.A1p + polar (R.ℓ1 + s) R.tL') - (R.Bp - polar s' R.tR')‖) ∧
    (∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc 0 R.pL, ∃ w ∈ segment ℝ R.A R.Bp,
      ‖(R.Bp - u * polar R.c' R.tw') - w‖ + ‖w - (R.A + polar s R.tL)‖ ≤
        ‖(R.Bp - u * polar R.c' R.tw') - (R.A1p + polar (R.ℓ1 + s) R.tL')‖) ∧
    (∀ u ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc 0 R.pR, ∃ w ∈ segment ℝ R.A R.Bp,
      ‖(R.Bp - u * polar R.c' R.tw') - w‖ + ‖w - (R.Bp - polar s' R.tR)‖ ≤
        ‖(R.Bp - u * polar R.c' R.tw') - (R.Bp - polar s' R.tR')‖) := by
  obtain ⟨K, _, ι, hι, hK⟩ := sectorCone
  have hpi := Real.pi_pos
  have h0 := R.hℓ1; have h1 := R.hpL; have h2 := R.hc; have h3 := R.hpR; have h4 := R.hc'
  have e1 := R.hrefl; have e2 := R.hθw; have e3 := R.hwθ; have e4 := R.hLw; have e5 := R.hwL
  have e6 := R.hwR; have e7 := R.hRL; have e8 := R.hw'1; have e9 := R.hw'2
  -- angle ranges (angles measured from `tL`)
  have rL : R.tL - R.tL ∈ Icc 0 (2 * Real.pi) := ⟨by simp, by simp; linarith⟩
  have rW : R.tw - R.tL ∈ Icc 0 (2 * Real.pi) := ⟨by linarith, by linarith⟩
  have r1 : R.θ1 + Real.pi - R.tL ∈ Icc 0 (2 * Real.pi) := ⟨by linarith, by linarith⟩
  -- planar identities
  have hA1 : R.A1p = R.A + polar R.ℓ1 (R.θ1 + Real.pi) := by
    rw [A1p, polar_add_pi]; ring
  have hBA1 : R.Bp - R.A1p = polar R.c' R.tw' := by
    rw [Bp, A1p, ← R.hchord]; ring
  have hBZ : R.Bp - (R.A + polar R.pL R.tL) = polar R.pR R.tR := by
    rw [Bp, ← R.hT]; ring
  have hBZ' : R.Bp - R.Z'p = polar R.pR R.tR' := by
    rw [Z'p, show R.Bp = R.A1p + polar R.c' R.tw' by rw [← hBA1]; ring, ← R.hT']; ring
  -- cone points and their distances
  have dA1Z : dist (kpt ι R.tL R.ℓ1 (R.θ1 + Real.pi)) (kpt ι R.tL R.pL R.tL) = R.ℓ1 + R.pL := by
    rw [dist_kpt hι.1 h0 h1 r1 rL, kd_apex h0 h1 (by rw [abs_of_nonneg (by linarith)]; linarith)]
  have dZB : dist (kpt ι R.tL R.pL R.tL) (kpt ι R.tL R.c R.tw) = R.pR := by
    rw [dist_kpt hι.1 h1 h2 rL rW, kd_planar (by rw [abs_le]; constructor <;> linarith),
      norm_sub_rev, ← norm_polar h3 R.tR, ← hBZ, Bp]
    congr 1; ring
  have dBA1 : dist (kpt ι R.tL R.c R.tw) (kpt ι R.tL R.ℓ1 (R.θ1 + Real.pi)) = R.c' := by
    rw [dist_kpt hι.1 h2 h0 rW r1, kd_planar (by rw [abs_le]; constructor <;> linarith),
      ← norm_polar h4 R.tw', ← hBA1, Bp, hA1]
    congr 1; ring
  -- planar comparison triangle
  have nA1Z' : ‖R.A1p - R.Z'p‖ = R.ℓ1 + R.pL := by
    rw [Z'p, show R.A1p - (R.A1p + polar (R.ℓ1 + R.pL) R.tL') = -polar (R.ℓ1 + R.pL) R.tL' by ring,
      norm_neg, norm_polar (by linarith)]
  have nZ'B : ‖R.Z'p - R.Bp‖ = R.pR := by rw [norm_sub_rev, hBZ', norm_polar h3]
  have nBA1 : ‖R.Bp - R.A1p‖ = R.c' := by rw [hBA1, norm_polar h4]
  -- geodesics
  have g1 := radPath_geod hι.1 (β0 := R.tL) h0 h1 r1 rL
    (by rw [abs_of_nonneg (by linarith)]; linarith)
  have g2 := segPath_geod hι.1 (β0 := R.tL) h1 h2 e4 e5 rL rW
  have g3 := segPath_geod hι.1 (β0 := R.tL) h2 h0 e3 (by linarith) rW r1
  have dZB' : dist (kpt ι R.tL R.pL R.tL) (kpt ι R.tL R.c R.tw) =
      ‖polar R.pL R.tL - polar R.c R.tw‖ := by
    rw [dist_kpt hι.1 h1 h2 rL rW, kd_planar (by rw [abs_le]; constructor <;> linarith)]
  have dBA1' : dist (kpt ι R.tL R.c R.tw) (kpt ι R.tL R.ℓ1 (R.θ1 + Real.pi)) =
      ‖polar R.c R.tw - polar R.ℓ1 (R.θ1 + Real.pi)‖ := by
    rw [dist_kpt hι.1 h2 h0 rW r1, kd_planar (by rw [abs_le]; constructor <;> linarith)]
  -- the left-chain point `s` on the radial side, and its comparison point
  have radpt : ∀ s ∈ Icc 0 R.pL, ∃ t ∈ Icc (0 : ℝ) 1,
      radPath ι R.tL R.ℓ1 (R.θ1 + Real.pi) R.tL (t * (R.ℓ1 + R.pL)) = kpt ι R.tL s R.tL ∧
      R.A1p + (t : ℂ) * (R.Z'p - R.A1p) = R.A1p + polar (R.ℓ1 + s) R.tL' := by
    intro s hs
    rcases eq_or_lt_of_le (show 0 ≤ R.ℓ1 + R.pL by linarith) with hz | hpos
    · have hl : R.ℓ1 = 0 := by linarith
      have hs0 : s = 0 := by linarith [hs.1, hs.2]
      refine ⟨0, ⟨le_refl _, zero_le_one⟩, ?_, ?_⟩
      · rw [zero_mul, radPath_left h0, sub_zero, hl, hs0]
        exact kpt_zero hι.1 r1 rL
      · rw [Complex.ofReal_zero, zero_mul, add_zero, hl, hs0, zero_add, polar_zero, add_zero]
    · refine ⟨(R.ℓ1 + s) / (R.ℓ1 + R.pL), ⟨div_nonneg (by linarith [hs.1]) hpos.le,
        (div_le_one hpos).2 (by linarith [hs.2])⟩, ?_, ?_⟩
      · rw [div_mul_cancel₀ _ hpos.ne']
        exact radPath_right hι.1 hs.1 r1 rL
      · rw [Z'p, add_sub_cancel_left, polar_smul, div_mul_cancel₀ _ hpos.ne']
  -- Lemma S (1): `B` against the radial side
  have S1 : ∀ s ∈ Icc 0 R.pL, dist (kpt ι R.tL R.c R.tw) (kpt ι R.tL s R.tL) ≤
      ‖R.Bp - (R.A1p + polar (R.ℓ1 + s) R.tL')‖ := by
    intro s hs
    obtain ⟨t, ht, hrad, hpl⟩ := radpt s hs
    have := lemmaS hK g1 (A := R.A1p) (B := R.Z'p) (V := R.Bp) (v := kpt ι R.tL R.c R.tw)
      (by rw [nA1Z', dA1Z]) (by rw [dBA1, nBA1]) (by rw [dist_comm, dZB, norm_sub_rev, nZ'B]) ht
    rwa [dA1Z, hrad, hpl] at this
  -- points of the side `[Z, B]` and the right chain
  have rightpt : ∀ s' ∈ Icc 0 R.pR, ∃ ρ φ, 0 ≤ ρ ∧ φ ∈ Icc R.tL R.tw ∧
      R.Bp - polar s' R.tR = R.A + polar ρ φ ∧ ∃ τ ∈ Icc (0 : ℝ) 1,
      segPath ι R.tL R.pL R.c R.tL R.tw (τ * dist (kpt ι R.tL R.pL R.tL) (kpt ι R.tL R.c R.tw)) =
        kpt ι R.tL ρ φ ∧
      R.Z'p + (τ : ℂ) * (R.Bp - R.Z'p) = R.Bp - polar s' R.tR' := by
    intro s' hs'
    rcases eq_or_lt_of_le h3 with hz | hpos
    · have hs0 : s' = 0 := by linarith [hs'.1, hs'.2]
      obtain ⟨ρ, φ, hρ, hφ, hpol, hseg⟩ := segPath_at hι.1 (β0 := R.tL) h1 h2 e4 e5 rL rW
        (τ := 1) ⟨zero_le_one, le_refl _⟩
      refine ⟨ρ, φ, hρ, hφ, ?_, 1, ⟨zero_le_one, le_refl _⟩, by rw [dZB']; exact hseg, ?_⟩
      · rw [hs0, polar_zero, sub_zero, Bp, ← hpol]; push_cast; ring
      · rw [hs0, polar_zero, sub_zero, Complex.ofReal_one, one_mul]; ring
    · set τ := 1 - s' / R.pR with hτdef
      have hτ : τ ∈ Icc (0 : ℝ) 1 := ⟨by rw [hτdef, sub_nonneg, div_le_one hpos]; exact hs'.2,
        by rw [hτdef]; linarith [div_nonneg hs'.1 hpos.le]⟩
      obtain ⟨ρ, φ, hρ, hφ, hpol, hseg⟩ := segPath_at hι.1 (β0 := R.tL) h1 h2 e4 e5 rL rW hτ
      have h1τ : ((1 - τ : ℝ) : ℂ) * polar R.pR R.tR = polar s' R.tR := by
        rw [polar_smul, hτdef, show 1 - (1 - s' / R.pR) = s' / R.pR by ring,
          div_mul_cancel₀ _ hpos.ne']
      have h1τ' : ((1 - τ : ℝ) : ℂ) * polar R.pR R.tR' = polar s' R.tR' := by
        rw [polar_smul, hτdef, show 1 - (1 - s' / R.pR) = s' / R.pR by ring,
          div_mul_cancel₀ _ hpos.ne']
      refine ⟨ρ, φ, hρ, hφ, ?_, τ, hτ, by rw [dZB']; exact hseg, ?_⟩
      · rw [← hpol, ← h1τ, ← hBZ, Bp]; push_cast; ring
      · rw [← h1τ', ← hBZ']; push_cast; ring
  -- the cone point of the chord point `X`
  have chordpt : ∀ u ∈ Icc (0 : ℝ) 1, ∃ ρ φ, 0 ≤ ρ ∧ φ ∈ Icc R.tw (R.θ1 + Real.pi) ∧
      R.Bp - (u : ℂ) * polar R.c' R.tw' = R.A + polar ρ φ ∧
      segPath ι R.tL R.c R.ℓ1 R.tw (R.θ1 + Real.pi)
        (u * dist (kpt ι R.tL R.c R.tw) (kpt ι R.tL R.ℓ1 (R.θ1 + Real.pi))) = kpt ι R.tL ρ φ := by
    intro u hu
    obtain ⟨ρ, φ, hρ, hφ, hpol, hseg⟩ := segPath_at hι.1 (β0 := R.tL) h2 h0 e3 (by linarith)
      rW r1 hu
    refine ⟨ρ, φ, hρ, hφ, ?_, by rw [dBA1']; exact hseg⟩
    rw [← hpol, ← hBA1, hA1, Bp]; ring
  -- Lemma S (3): `Z` against the chord side
  have S3 : ∀ u ∈ Icc (0 : ℝ) 1,
      dist (kpt ι R.tL R.pL R.tL) (segPath ι R.tL R.c R.ℓ1 R.tw (R.θ1 + Real.pi)
        (u * dist (kpt ι R.tL R.c R.tw) (kpt ι R.tL R.ℓ1 (R.θ1 + Real.pi)))) ≤
      ‖R.Z'p - (R.Bp - (u : ℂ) * polar R.c' R.tw')‖ := by
    intro u hu
    have := lemmaS hK g3 (A := R.Bp) (B := R.A1p) (V := R.Z'p) (v := kpt ι R.tL R.pL R.tL)
      (by rw [nBA1, dBA1]) (by rw [dZB, nZ'B]) (by rw [dist_comm, dA1Z, norm_sub_rev, nA1Z'])
      hu
    rwa [show R.Bp + (u : ℂ) * (R.A1p - R.Bp) = R.Bp - (u : ℂ) * polar R.c' R.tw' by
      rw [← hBA1]; ring] at this
  -- distances of `X` to the chord ends
  have XB : ∀ u ∈ Icc (0 : ℝ) 1,
      dist (segPath ι R.tL R.c R.ℓ1 R.tw (R.θ1 + Real.pi)
        (u * dist (kpt ι R.tL R.c R.tw) (kpt ι R.tL R.ℓ1 (R.θ1 + Real.pi)))) (kpt ι R.tL R.c R.tw) =
      ‖(R.Bp - (u : ℂ) * polar R.c' R.tw') - R.Bp‖ := by
    intro u hu
    have hm : u * dist (kpt ι R.tL R.c R.tw) (kpt ι R.tL R.ℓ1 (R.θ1 + Real.pi)) ∈
        Icc 0 (dist (kpt ι R.tL R.c R.tw) (kpt ι R.tL R.ℓ1 (R.θ1 + Real.pi))) :=
      ⟨mul_nonneg hu.1 dist_nonneg, mul_le_of_le_one_left dist_nonneg hu.2⟩
    have hz : (0 : ℝ) ∈ Icc 0 (dist (kpt ι R.tL R.c R.tw) (kpt ι R.tL R.ℓ1 (R.θ1 + Real.pi))) :=
      ⟨le_refl _, dist_nonneg⟩
    have key := g3.2.2 _ hm _ hz
    rw [g3.1] at key
    rw [key, sub_zero, abs_of_nonneg hm.1, dBA1,
      show R.Bp - (u : ℂ) * polar R.c' R.tw' - R.Bp = -((u : ℂ) * polar R.c' R.tw') by ring,
      norm_neg, polar_smul, norm_polar (mul_nonneg hu.1 h4)]
  have XA1 : ∀ u ∈ Icc (0 : ℝ) 1,
      dist (segPath ι R.tL R.c R.ℓ1 R.tw (R.θ1 + Real.pi)
        (u * dist (kpt ι R.tL R.c R.tw) (kpt ι R.tL R.ℓ1 (R.θ1 + Real.pi))))
        (kpt ι R.tL R.ℓ1 (R.θ1 + Real.pi)) =
      ‖(R.Bp - (u : ℂ) * polar R.c' R.tw') - R.A1p‖ := by
    intro u hu
    have hm : u * dist (kpt ι R.tL R.c R.tw) (kpt ι R.tL R.ℓ1 (R.θ1 + Real.pi)) ∈
        Icc 0 (dist (kpt ι R.tL R.c R.tw) (kpt ι R.tL R.ℓ1 (R.θ1 + Real.pi))) :=
      ⟨mul_nonneg hu.1 dist_nonneg, mul_le_of_le_one_left dist_nonneg hu.2⟩
    have hl : dist (kpt ι R.tL R.c R.tw) (kpt ι R.tL R.ℓ1 (R.θ1 + Real.pi)) ∈
        Icc 0 (dist (kpt ι R.tL R.c R.tw) (kpt ι R.tL R.ℓ1 (R.θ1 + Real.pi))) :=
      ⟨dist_nonneg, le_refl _⟩
    have key := g3.2.2 _ hm _ hl
    rw [g3.2.1] at key
    rw [key, dBA1,
      show R.Bp - (u : ℂ) * polar R.c' R.tw' - R.A1p = ((1 - u : ℝ) : ℂ) * polar R.c' R.tw' by
        rw [← hBA1]; push_cast; ring,
      polar_smul, norm_polar (mul_nonneg (by linarith [hu.2]) h4)]
    rw [abs_of_nonpos (by nlinarith [hu.2])]; ring
  -- the crossing: window paths are no longer than cone distances
  have crossing : ∀ (X W : ℂ) (ρX φX ρW φW sX sW ψ' : ℝ), 0 ≤ ρX → 0 ≤ ρW →
      φX ∈ Icc R.tw (R.θ1 + Real.pi) → φW ∈ Icc R.tL R.tw →
      X = R.A + polar ρX φX → W = R.A + polar ρW φW →
      0 ≤ sX → X = R.Bp + polar sX (R.tw' + Real.pi) → 0 ≤ sW → W = R.Bp + polar sW ψ' →
      R.tw + Real.pi ≤ ψ' → ψ' - (R.tw' + Real.pi) ≤ Real.pi →
      ∃ w ∈ segment ℝ R.A R.Bp, ‖X - w‖ + ‖w - W‖ ≤
        dist (kpt ι R.tL ρX φX) (kpt ι R.tL ρW φW) := by
    intro X W ρX φX ρW φW sX sW ψ' hρX hρW hφX hφW hX hW hsX hXB hsW hWB hψ'1 hψ'2
    rw [dist_kpt hι.1 hρX hρW ⟨by linarith [hφX.1], by linarith [hφX.2]⟩
      ⟨by linarith [hφW.1], by linarith [hφW.2]⟩]
    by_cases hvis : φX - φW ≤ Real.pi
    · rw [kd_planar (by rw [abs_le]; constructor <;> linarith [hφX.1, hφW.2])]
      obtain ⟨w, hw, heq⟩ := window_cross h2 rfl hρX hX hρW hW hφW.2 hφX.1 hvis hsX hXB hsW hWB
        (by linarith) hψ'1 hψ'2
      refine ⟨w, hw, le_of_eq ?_⟩
      rw [heq, hX, hW]; congr 1; ring
    · push_neg at hvis
      rw [kd_apex hρX hρW (by rw [abs_of_nonneg (by linarith)]; linarith)]
      refine ⟨R.A, left_mem_segment ℝ R.A R.Bp, le_of_eq ?_⟩
      rw [hX, hW, add_sub_cancel_left, show R.A - (R.A + polar ρW φW) = -polar ρW φW by ring,
        norm_neg, norm_polar hρX, norm_polar hρW]
  refine ⟨?_, ?_, ?_⟩
  · -- F3
    intro s hs s' hs'
    obtain ⟨ρ, φ, hρ, hφ, hW2, τ, hτ, hseg, hW2'⟩ := rightpt s' hs'
    have hVA : dist (kpt ι R.tL s R.tL) (kpt ι R.tL R.pL R.tL) ≤
        ‖(R.A1p + polar (R.ℓ1 + s) R.tL') - R.Z'p‖ := by
      rw [dist_kpt hι.1 hs.1 h1 rL rL, kd_same, Z'p, add_sub_add_left_eq_sub,
        norm_polar_sub_same]
      rw [abs_of_nonpos (by linarith [hs.2]), abs_of_nonpos (by linarith [hs.2])]; ring_nf; rfl
    have hVB : dist (kpt ι R.tL s R.tL) (kpt ι R.tL R.c R.tw) ≤
        ‖(R.A1p + polar (R.ℓ1 + s) R.tL') - R.Bp‖ := by
      rw [dist_comm, norm_sub_rev]; exact S1 s hs
    have := lemmaS hK g2 (A := R.Z'p) (B := R.Bp) (V := R.A1p + polar (R.ℓ1 + s) R.tL')
      (by rw [nZ'B, dZB]) hVA hVB hτ
    rw [hseg, hW2'] at this
    calc ‖(R.A + polar s R.tL) - (R.Bp - polar s' R.tR)‖
        = dist (kpt ι R.tL s R.tL) (kpt ι R.tL ρ φ) := by
          rw [dist_kpt hι.1 hs.1 hρ rL ⟨by linarith [hφ.1], by linarith [hφ.2]⟩,
            kd_planar (by rw [abs_le]; constructor <;> linarith [hφ.1, hφ.2]), hW2]
          congr 1; ring
      _ ≤ _ := this
  · -- F2, left chain
    intro u hu s hs
    obtain ⟨ρX, φX, hρX, hφX, hX, hsegX⟩ := chordpt u hu
    obtain ⟨t, ht, hrad, hpl⟩ := radpt s hs
    have hS := lemmaS hK g1 (A := R.A1p) (B := R.Z'p) (V := R.Bp - (u : ℂ) * polar R.c' R.tw')
      (v := segPath ι R.tL R.c R.ℓ1 R.tw (R.θ1 + Real.pi)
        (u * dist (kpt ι R.tL R.c R.tw) (kpt ι R.tL R.ℓ1 (R.θ1 + Real.pi))))
      (by rw [nA1Z', dA1Z]) (le_of_eq (XA1 u hu))
      (by rw [dist_comm, norm_sub_rev]; exact S3 u hu) ht
    rw [dA1Z, hrad, hpl, hsegX] at hS
    -- B-cone data
    obtain ⟨ρ', ψ', hρ', hψ', hWB⟩ := dir_between2 (α := R.tw + Real.pi) (β := R.tL + 2 * Real.pi)
      (r := R.c) (s := s) (by linarith) (by linarith) h2 hs.1
    obtain ⟨w, hw, hle⟩ := crossing (R.Bp - (u : ℂ) * polar R.c' R.tw') (R.A + polar s R.tL)
      ρX φX s R.tL (u * R.c') ρ' ψ' hρX hs.1 hφX ⟨le_refl _, e4⟩ hX rfl (mul_nonneg hu.1 h4)
      (by rw [polar_add_pi, ← polar_smul]; ring) hρ'
      (by rw [← hWB, polar_add_two_pi, polar_add_pi, Bp]; ring) hψ'.1 (by linarith [hψ'.2])
    exact ⟨w, hw, hle.trans hS⟩
  · -- F2, right chain
    intro u hu s' hs'
    obtain ⟨ρX, φX, hρX, hφX, hX, hsegX⟩ := chordpt u hu
    obtain ⟨ρ, φ, hρ, hφ, hW2, τ, hτ, hseg, hW2'⟩ := rightpt s' hs'
    have hS := lemmaS hK g2 (A := R.Z'p) (B := R.Bp) (V := R.Bp - (u : ℂ) * polar R.c' R.tw')
      (v := segPath ι R.tL R.c R.ℓ1 R.tw (R.θ1 + Real.pi)
        (u * dist (kpt ι R.tL R.c R.tw) (kpt ι R.tL R.ℓ1 (R.θ1 + Real.pi))))
      (by rw [nZ'B, dZB]) (by rw [dist_comm, norm_sub_rev]; exact S3 u hu) (le_of_eq (XB u hu)) hτ
    rw [hseg, hW2', hsegX] at hS
    obtain ⟨w, hw, hle⟩ := crossing (R.Bp - (u : ℂ) * polar R.c' R.tw') (R.Bp - polar s' R.tR)
      ρX φX ρ φ (u * R.c') s' (R.tR + Real.pi) hρX hρ hφX hφ hX hW2 (mul_nonneg hu.1 h4)
      (by rw [polar_add_pi, ← polar_smul]; ring) hs'.1 (by rw [polar_add_pi]; ring)
      (by linarith) (by linarith)
    exact ⟨w, hw, hle.trans hS⟩

end ReflexCfg

/-- The triangle inequality for the merged triangle: `ℓ1 + pL ≤ c' + pR` (in the sector cone). -/
theorem reflex_tri {ℓ1 pL c pR c' θ1 tL tw tR tw' : ℝ} (hℓ1 : 0 ≤ ℓ1) (hpL : 0 ≤ pL)
    (hc : 0 ≤ c) (hpR : 0 ≤ pR) (hc' : 0 ≤ c') (hrefl : tL ≤ θ1) (hθw : θ1 ≤ tw)
    (hwθ : tw ≤ θ1 + Real.pi) (_hLw : tL ≤ tw) (hwL : tw - tL ≤ Real.pi)
    (hT : polar pL tL + polar pR tR = polar c tw)
    (hchord : polar ℓ1 θ1 + polar c tw = polar c' tw') : ℓ1 + pL ≤ c' + pR := by
  obtain ⟨K, _, ι, hι, -⟩ := sectorCone
  have hpi := Real.pi_pos
  have rL : tL - tL ∈ Icc 0 (2 * Real.pi) := ⟨by simp, by simp; linarith⟩
  have rW : tw - tL ∈ Icc 0 (2 * Real.pi) := ⟨by linarith, by linarith⟩
  have r1 : θ1 + Real.pi - tL ∈ Icc 0 (2 * Real.pi) := ⟨by linarith, by linarith⟩
  have d1 : dist (kpt ι tL ℓ1 (θ1 + Real.pi)) (kpt ι tL pL tL) = ℓ1 + pL := by
    rw [dist_kpt hι.1 hℓ1 hpL r1 rL, kd_apex hℓ1 hpL (by rw [abs_of_nonneg (by linarith)]; linarith)]
  have d2 : dist (kpt ι tL ℓ1 (θ1 + Real.pi)) (kpt ι tL c tw) = c' := by
    rw [dist_kpt hι.1 hℓ1 hc r1 rW, kd_planar (by rw [abs_le]; constructor <;> linarith),
      polar_add_pi, ← norm_polar hc' tw', ← hchord, norm_sub_rev]
    congr 1; ring
  have d3 : dist (kpt ι tL c tw) (kpt ι tL pL tL) = pR := by
    rw [dist_kpt hι.1 hc hpL rW rL, kd_planar (by rw [abs_le]; constructor <;> linarith),
      ← norm_polar hpR tR, ← hT]
    congr 1; ring
  have := dist_triangle (kpt ι tL ℓ1 (θ1 + Real.pi)) (kpt ι tL c tw) (kpt ι tL pL tL)
  rw [d1, d2, d3] at this
  exact this

end CapsetPaper.PartII.Maj

end
