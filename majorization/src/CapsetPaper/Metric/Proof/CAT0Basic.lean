/-
Adapted on 16 Dec 2026 for Lean 4.24 from Tejasvi Singh Tomar's
euclidean-prices-tensors-graphs, anc/lean, 9f03cecf86ec89d913babc70d65d04c19db5d66b.
Apache License 2.0. See upstream/LICENSE. Changes described in README.md.
-/
import CapsetPaper.Metric.Library
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# CAT(0) basics

From the CN definition of CAT(0) (`Geom.IsCAT0`):

* `cat0_stewart : CAT0_stewart` — comparison + Stewart: for the point `m_t` at fraction `t` of a
  geodesic from `a` to `b`, `d(v, m_t)² ≤ (1-t) d(v,a)² + t d(v,b)² - t(1-t) d(a,b)²`.
  Proof: `ψ(t) = d(v, m_t)² - t² d(a,b)² - (affine)` is continuous, vanishes at `0, 1`, and is
  midpoint convex by the CN inequality (the midpoint of `m_s, m_{s'}` on the geodesic is
  `m_{(s+s')/2}`); a continuous midpoint-convex function vanishing at the ends is `≤ 0`
  (`le_zero_of_midpoint_convex`, by the first maximum point).
* `cat0_uniquelyGeodesic : CAT0_uniquelyGeodesic` — from `cat0_stewart` with `v` on the other
  geodesic.
* `cat0_bergNikolaev : CAT0_BergNikolaev` — CN at the midpoint of `[x, z]` from `y` and from `w`.
* `cat0_book_row : CAT0_book_row` — Stewart at `m_t`, `√X ≤ (X + m²)/(2m)`, triangle inequality.
-/

section

namespace CapsetPaper.Geom

open Set Filter Topology

universe u

/-! ### A continuous midpoint-convex function vanishing at the ends is nonpositive -/

/-- If `ψ` is continuous on `[0, 1]`, `ψ 0 ≤ 0`, `ψ 1 ≤ 0`, and
`ψ ((s + s')/2) ≤ (ψ s + ψ s')/2` for `s, s' ∈ [0, 1]`, then `ψ ≤ 0` on `[0, 1]`. -/
theorem le_zero_of_midpoint_convex {ψ : ℝ → ℝ} (hc : ContinuousOn ψ (Icc 0 1)) (h0 : ψ 0 ≤ 0)
    (h1 : ψ 1 ≤ 0)
    (hmid : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, ψ ((s + s') / 2) ≤ (ψ s + ψ s') / 2) :
    ∀ t ∈ Icc (0 : ℝ) 1, ψ t ≤ 0 := by
  by_contra hne
  simp only [not_forall, not_le] at hne
  obtain ⟨t₀, ht₀, hpos⟩ := hne
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨t₀, ht₀⟩ hc
  set M := ψ x with hM
  have hMpos : 0 < M := lt_of_lt_of_le hpos (hmax ht₀)
  -- the set of maximum points is compact and nonempty; take its least element
  set S := Icc (0 : ℝ) 1 ∩ ψ ⁻¹' {M} with hS
  have hSc : IsCompact S :=
    isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_singleton) inter_subset_left
  have hSne : S.Nonempty := ⟨x, hx, rfl⟩
  have ht1 := hSc.sInf_mem hSne
  set t₁ := sInf S with ht₁def
  obtain ⟨ht₁I, ht₁M⟩ := ht1
  simp only [mem_preimage, mem_singleton_iff] at ht₁M
  have hne0 : t₁ ≠ 0 := by
    intro h; rw [h] at ht₁M; linarith
  have hne1 : t₁ ≠ 1 := by
    intro h; rw [h] at ht₁M; linarith
  have hlt0 : 0 < t₁ := lt_of_le_of_ne ht₁I.1 (Ne.symm hne0)
  have hlt1 : t₁ < 1 := lt_of_le_of_ne ht₁I.2 hne1
  set δ := min t₁ (1 - t₁) with hδ
  have hδpos : 0 < δ := lt_min hlt0 (by linarith)
  have hδ1 : δ ≤ t₁ := min_le_left _ _
  have hδ2 : δ ≤ 1 - t₁ := min_le_right _ _
  have hsI : t₁ - δ ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hs'I : t₁ + δ ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hm := hmid _ hsI _ hs'I
  have hmeq : (t₁ - δ + (t₁ + δ)) / 2 = t₁ := by ring
  rw [hmeq, ht₁M] at hm
  have hle' : ψ (t₁ + δ) ≤ M := hmax hs'I
  have hlt' : ψ (t₁ - δ) < M := by
    rcases lt_or_eq_of_le (show ψ (t₁ - δ) ≤ M from hmax hsI) with h | h
    · exact h
    · exfalso
      have hmem : t₁ - δ ∈ S := ⟨hsI, by simpa [mem_preimage] using h⟩
      have := csInf_le hSc.bddBelow hmem
      linarith
  linarith

/-! ### Geodesic paths -/

variable {X : Type*} [MetricSpace X]

/-- On a geodesic path from `a` to `b`, the points at fractions `s, s' ∈ [0, 1]` are at distance
`|s - s'| · d(a, b)`. -/
theorem IsGeodesicPath.dist_frac {c : ℝ → X} {a b : X} (hc : IsGeodesicPath c a b) {s s' : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1) :
    dist (c (s * dist a b)) (c (s' * dist a b)) = |s - s'| * dist a b := by
  have hL := dist_nonneg (x := a) (y := b)
  have h1 : s * dist a b ∈ Icc (0 : ℝ) (dist a b) :=
    ⟨mul_nonneg hs.1 hL, by nlinarith [hs.2]⟩
  have h2 : s' * dist a b ∈ Icc (0 : ℝ) (dist a b) :=
    ⟨mul_nonneg hs'.1 hL, by nlinarith [hs'.2]⟩
  rw [hc.2.2 _ h1 _ h2, ← sub_mul, abs_mul, abs_of_nonneg hL]

theorem IsGeodesicPath.frac_zero {c : ℝ → X} {a b : X} (hc : IsGeodesicPath c a b) :
    c (0 * dist a b) = a := by rw [zero_mul]; exact hc.1

theorem IsGeodesicPath.frac_one {c : ℝ → X} {a b : X} (hc : IsGeodesicPath c a b) :
    c (1 * dist a b) = b := by rw [one_mul]; exact hc.2.1

/-- On a geodesic path, the point at fraction `(s + s')/2` is a midpoint of the points at
fractions `s` and `s'`. -/
theorem IsGeodesicPath.isMidpoint_frac {c : ℝ → X} {a b : X} (hc : IsGeodesicPath c a b) {s s' : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1) :
    IsMidpoint (c ((s + s') / 2 * dist a b)) (c (s * dist a b)) (c (s' * dist a b)) := by
  have hm : (s + s') / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1, hs'.1], by linarith [hs.2, hs'.2]⟩
  refine ⟨?_, ?_⟩
  · rw [hc.dist_frac hs hm, hc.dist_frac hs hs']
    rw [show s - (s + s') / 2 = (s - s') / 2 by ring, abs_div, abs_two]
    ring
  · rw [hc.dist_frac hm hs', hc.dist_frac hs hs']
    rw [show (s + s') / 2 - s' = (s - s') / 2 by ring, abs_div, abs_two]
    ring

/-- `t ↦ c (t · d(a, b))` is continuous on `[0, 1]` for a geodesic path `c` from `a` to `b`. -/
theorem IsGeodesicPath.continuousOn_frac {c : ℝ → X} {a b : X} (hc : IsGeodesicPath c a b) :
    ContinuousOn (fun t => c (t * dist a b)) (Icc 0 1) := by
  have hL := dist_nonneg (x := a) (y := b)
  have hlip : LipschitzOnWith (Real.toNNReal (dist a b)) (fun t => c (t * dist a b)) (Icc 0 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs s' hs' => ?_
    rw [hc.dist_frac hs hs', Real.dist_eq, Real.coe_toNNReal _ hL, mul_comm]
  exact hlip.continuousOn

/-- Distance from the start along a geodesic path. -/
theorem IsGeodesicPath.dist_start {c : ℝ → X} {a b : X} (hc : IsGeodesicPath c a b) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) (dist a b)) : dist a (c s) = s := by
  have := hc.2.2 0 ⟨le_refl _, dist_nonneg⟩ s hs
  rw [hc.1, zero_sub, abs_neg, abs_of_nonneg hs.1] at this
  exact this

/-- Distance to the end along a geodesic path. -/
theorem IsGeodesicPath.dist_end {c : ℝ → X} {a b : X} (hc : IsGeodesicPath c a b) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) (dist a b)) : dist (c s) b = dist a b - s := by
  have := hc.2.2 s hs (dist a b) ⟨dist_nonneg, le_refl _⟩
  rw [hc.2.1, abs_of_nonpos (by linarith [hs.2])] at this
  linarith

/-! ### Stewart's inequality in CAT(0) spaces -/

/-- **Comparison + Stewart in a CAT(0) space** [BH, II.1.1]. -/
theorem cat0_stewart : CAT0_stewart.{u} := by
  intro X _ hX a b v c hc t ht
  obtain ⟨_, hCN⟩ := hX
  set L := dist a b with hLdef
  -- ψ(s) = d(v, m_s)² - s² L² - (1 - s) d(v,a)² - s (d(v,b)² - L²)
  set ψ : ℝ → ℝ := fun s =>
    dist v (c (s * L)) ^ 2 - s ^ 2 * L ^ 2 - (1 - s) * dist v a ^ 2 - s * (dist v b ^ 2 - L ^ 2)
    with hψ
  have hcont : ContinuousOn ψ (Icc 0 1) := by
    have h1 : ContinuousOn (fun s => dist v (c (s * L))) (Icc 0 1) :=
      (Continuous.dist continuous_const continuous_id).comp_continuousOn hc.continuousOn_frac
    refine ((((h1.pow 2).sub ?_).sub ?_).sub ?_)
    · exact (continuousOn_id.pow 2).mul continuousOn_const
    · exact (continuousOn_const.sub continuousOn_id).mul continuousOn_const
    · exact continuousOn_id.mul continuousOn_const
  have h0 : ψ 0 ≤ 0 := by
    simp only [hψ]
    rw [hc.frac_zero]
    ring_nf
    exact le_refl _
  have h1 : ψ 1 ≤ 0 := by
    simp only [hψ]
    rw [hc.frac_one]
    ring_nf
    exact le_refl _
  have hmid : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, ψ ((s + s') / 2) ≤ (ψ s + ψ s') / 2 := by
    intro s hs s' hs'
    have hCN' := hCN v _ _ _ (hc.isMidpoint_frac hs hs')
    rw [hc.dist_frac hs hs'] at hCN'
    simp only [hψ]
    have habs : |s - s'| ^ 2 = (s - s') ^ 2 := sq_abs _
    rw [mul_pow, habs] at hCN'
    nlinarith [hCN']
  have := le_zero_of_midpoint_convex hcont h0 h1 hmid t ht
  simp only [hψ] at this
  nlinarith [this]

/-! ### Unique geodesics -/

/-- **CAT(0) spaces are uniquely geodesic** [BH, II.1.4(1)]. -/
theorem cat0_uniquelyGeodesic : CAT0_uniquelyGeodesic.{u} := by
  intro X _ hX
  refine ⟨hX.1, ?_⟩
  intro x y c c' hc hc' t ht
  set L := dist x y with hL
  rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with hL0 | hLpos
  · -- `L = 0`: `t = 0`
    have ht0 : t = 0 := le_antisymm (by linarith [ht.2, hL0, hL]) ht.1
    rw [ht0, hc.1, hc'.1]
  · set s := t / L with hs
    have hsI : s ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg ht.1 hLpos.le, (div_le_one hLpos).2 ht.2⟩
    have hLne : L ≠ 0 := by rw [hL]; exact hLpos.ne'
    have hst : s * L = t := by rw [hs]; field_simp
    have key := cat0_stewart X hX x y (c' t) c hc s hsI
    rw [hst] at key
    -- distances from `c' t` to the endpoints
    have hdx : dist (c' t) x = t := by
      have := hc'.2.2 t ht 0 ⟨le_refl _, ht.1.trans ht.2⟩
      rw [hc'.1, sub_zero, abs_of_nonneg ht.1] at this
      exact this
    have hdy : dist (c' t) y = L - t := by
      have := hc'.2.2 t ht L ⟨ht.1.trans ht.2, le_refl _⟩
      rw [hc'.2.1, abs_of_nonpos (by linarith [ht.2])] at this
      linarith
    rw [hdx, hdy, ← hst] at key
    have hz : dist (c' (s * L)) (c (s * L)) ^ 2 ≤ 0 := by nlinarith [key]
    have hz' : dist (c' (s * L)) (c (s * L)) = 0 := by
      nlinarith [dist_nonneg (x := c' (s * L)) (y := c (s * L))]
    rw [hst] at hz'
    exact (dist_eq_zero.1 hz').symm

/-! ### The Berg–Nikolaev inequality -/

/-- **Berg–Nikolaev inequality** in CAT(0) spaces: CN at the midpoint of `[x, z]`, seen from `y`
and from `w`. -/
theorem cat0_bergNikolaev : CAT0_BergNikolaev.{u} := by
  intro X _ hX x y z w
  obtain ⟨hgeod, hCN⟩ := hX
  obtain ⟨c, hc⟩ := hgeod x z
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_refl _, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_refl _⟩
  have hm := hc.isMidpoint_frac h0 h1
  rw [hc.frac_zero, hc.frac_one] at hm
  set m := c ((0 + 1) / 2 * dist x z)
  have hy := hCN y x z m hm
  have hw := hCN w x z m hm
  have htri : dist y w ≤ dist y m + dist m w := dist_triangle _ _ _
  have hsq : dist y w ^ 2 ≤ 2 * dist y m ^ 2 + 2 * dist m w ^ 2 := by
    have h0' := dist_nonneg (x := y) (y := w)
    nlinarith [sq_nonneg (dist y m - dist m w)]
  rw [dist_comm m w] at hsq
  rw [dist_comm y x, dist_comm w x, dist_comm w z] at *
  nlinarith [hy, hw, hsq]

/-! ### Book rows -/

/-- `√X ≤ (X + m²)/(2m)` in the form used: if `0 ≤ d` and `d² ≤ X` and `m > 0` then
`d ≤ (X + m²)/(2m)`. -/
theorem le_amgm_of_sq_le {d X m : ℝ} (_hd : 0 ≤ d) (hdX : d ^ 2 ≤ X) (hm : 0 < m) :
    d ≤ (X + m ^ 2) / (2 * m) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (d - m)]

/-- **Book rows** (Definition 8.13 (R3), display (24)) in CAT(0) spaces. -/
theorem cat0_book_row : CAT0_book_row.{u} := by
  intro X _ hX a b c c' t mc mc' ht0 ht1 hmc hmc'
  obtain ⟨g, hg⟩ := hX.1 a b
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht0.le, ht1.le⟩
  set mt := g (t * dist a b)
  have hc := cat0_stewart X hX a b c g hg t htI
  have hc' := cat0_stewart X hX a b c' g hg t htI
  have e1 := le_amgm_of_sq_le dist_nonneg hc hmc
  have e2 := le_amgm_of_sq_le dist_nonneg hc' hmc'
  have htri : dist c c' ≤ dist c mt + dist c' mt := by
    have := dist_triangle c mt c'
    rw [dist_comm mt c'] at this
    exact this
  linarith

end CapsetPaper.Geom

end

#print axioms CapsetPaper.Geom.cat0_stewart
#print axioms CapsetPaper.Geom.cat0_uniquelyGeodesic
#print axioms CapsetPaper.Geom.cat0_bergNikolaev
#print axioms CapsetPaper.Geom.cat0_book_row
