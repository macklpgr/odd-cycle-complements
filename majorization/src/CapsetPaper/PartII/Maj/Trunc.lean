/-
Adapted on 16 Dec 2026 for Lean 4.24 from Tejasvi Singh Tomar's
euclidean-prices-tensors-graphs, anc/lean, 9f03cecf86ec89d913babc70d65d04c19db5d66b.
Apache License 2.0. See upstream/LICENSE. Changes described in README.md.
-/
import CapsetPaper.Metric.Proof.ConeCN
import CapsetPaper.Metric.Proof.Cone
import UnitAngle

/-!
# The `π`-truncated interval and the sector cone (Proposition 10.4, majorization)

`TruncI` is `[0, 2π]` with the metric `min |φ - ψ| π`.  It is CAT(1): a triangle of perimeter
`< 2π` lies in an interval of length `< π`, its sides are straight, and the spherical comparison
follows from the triangle inequality on `S²` through the extreme vertices.  Its Euclidean cone is
CAT(0) (`cone_CAT0_of_CAT1`, Berestovskii's theorem): it is the planar sector of any angle
`≤ 2π`, with distance `√(r² + r'² - 2rr' cos (min |φ - φ'| π))`.
-/

section

namespace CapsetPaper.PartII.Maj

open Set Geom

/-- `min x p ≤ min y p + min z p` when `x ≤ y + z` (truncated triangle inequality). -/
theorem trunc_tri {x y z p : ℝ} (hxyz : x ≤ y + z) (hy : 0 ≤ y) (hz : 0 ≤ z) (hp : 0 ≤ p) :
    min x p ≤ min y p + min z p := by
  rcases le_total y p with h1 | h1 <;> rcases le_total z p with h2 | h2
  · rw [min_eq_left h1, min_eq_left h2]; exact (min_le_left _ _).trans hxyz
  · rw [min_eq_left h1, min_eq_right h2]; exact (min_le_right _ _).trans (by linarith)
  · rw [min_eq_right h1, min_eq_left h2]; exact (min_le_right _ _).trans (by linarith)
  · rw [min_eq_right h1, min_eq_right h2]; exact (min_le_right _ _).trans (by linarith)

/-- The interval `[0, 2π]` (to carry the `π`-truncated metric). -/
def TruncI : Type := {φ : ℝ // φ ∈ Icc 0 (2 * Real.pi)}

noncomputable instance : MetricSpace TruncI where
  dist a b := min |a.1 - b.1| Real.pi
  dist_self a := by
    show min |a.1 - a.1| Real.pi = 0
    rw [sub_self, abs_zero, min_eq_left Real.pi_pos.le]
  dist_comm a b := by
    show min |a.1 - b.1| Real.pi = min |b.1 - a.1| Real.pi
    rw [abs_sub_comm]
  dist_triangle a b c := by
    show min |a.1 - c.1| Real.pi ≤ min |a.1 - b.1| Real.pi + min |b.1 - c.1| Real.pi
    exact trunc_tri (abs_sub_le _ _ _) (abs_nonneg _) (abs_nonneg _) Real.pi_pos.le
  eq_of_dist_eq_zero := by
    intro a b h
    change min |a.1 - b.1| Real.pi = 0 at h
    rcases le_total |a.1 - b.1| Real.pi with h1 | h1
    · rw [min_eq_left h1, abs_eq_zero, sub_eq_zero] at h
      exact Subtype.ext h
    · rw [min_eq_right h1] at h
      exact absurd h Real.pi_pos.ne'

theorem truncI_dist (a b : TruncI) : dist a b = min |a.1 - b.1| Real.pi := rfl

theorem truncI_diam : DiamLePi TruncI := fun _ _ => min_le_right _ _

theorem truncI_dist_eq {a b : TruncI} (h : dist a b < Real.pi) : dist a b = |a.1 - b.1| := by
  rw [truncI_dist] at h ⊢
  rcases le_total |a.1 - b.1| Real.pi with h1 | h1
  · exact min_eq_left h1
  · rw [min_eq_right h1] at h; exact absurd h (lt_irrefl _)

theorem truncI_dist_eq_of_le {a b : TruncI} (h : |a.1 - b.1| ≤ Real.pi) :
    dist a b = |a.1 - b.1| := min_eq_left h

/-- Clamp to `[0, 2π]`. -/
noncomputable def clampI (x : ℝ) : ℝ := max 0 (min (2 * Real.pi) x)

theorem clampI_mem (x : ℝ) : clampI x ∈ Icc 0 (2 * Real.pi) :=
  ⟨le_max_left _ _, max_le (by positivity) (min_le_left _ _)⟩

theorem clampI_of_mem {x : ℝ} (h : x ∈ Icc 0 (2 * Real.pi)) : clampI x = x := by
  unfold clampI; rw [min_eq_right h.2, max_eq_right h.1]

/-- The point of `TruncI` nearest to `x`. -/
noncomputable def toTI (x : ℝ) : TruncI := ⟨clampI x, clampI_mem x⟩

theorem toTI_val (x : ℝ) : (toTI x).1 = clampI x := rfl

theorem toTI_self (a : TruncI) : toTI a.1 = a := Subtype.ext (clampI_of_mem a.2)

/-- `TruncI` is `π`-geodesic: straight paths. -/
theorem truncI_geodesic : IsDGeodesic Real.pi TruncI := by
  intro a b hab
  have hd := truncI_dist_eq hab
  set σ : ℝ := if a.1 ≤ b.1 then 1 else -1 with hσ
  have hσb : a.1 + σ * |a.1 - b.1| = b.1 := by
    rw [hσ]
    split_ifs with h
    · rw [abs_of_nonpos (by linarith)]; ring
    · rw [abs_of_pos (by linarith)]; ring
  have hmem : ∀ s ∈ Icc (0 : ℝ) |a.1 - b.1|, a.1 + σ * s ∈ Icc 0 (2 * Real.pi) := by
    intro s hs
    have ha := a.2; have hb := b.2
    rw [hσ]
    split_ifs with h
    · rw [abs_of_nonpos (by linarith)] at hs
      constructor <;> nlinarith [hs.1, hs.2, ha.1, ha.2, hb.1, hb.2]
    · rw [abs_of_pos (by linarith)] at hs
      constructor <;> nlinarith [hs.1, hs.2, ha.1, ha.2, hb.1, hb.2]
  refine ⟨fun s => toTI (a.1 + σ * s), ?_, ?_, ?_⟩
  · show toTI (a.1 + σ * 0) = a
    rw [mul_zero, add_zero]
    exact toTI_self a
  · show toTI (a.1 + σ * dist a b) = b
    rw [hd, hσb]
    exact toTI_self b
  · intro s hs t ht
    rw [hd] at hs ht
    show min |(toTI (a.1 + σ * s)).1 - (toTI (a.1 + σ * t)).1| Real.pi = |s - t|
    rw [toTI_val, toTI_val, clampI_of_mem (hmem s hs), clampI_of_mem (hmem t ht)]
    have hσ1 : |σ| = 1 := by rw [hσ]; split_ifs <;> simp
    have e : |a.1 + σ * s - (a.1 + σ * t)| = |s - t| := by
      rw [show a.1 + σ * s - (a.1 + σ * t) = σ * (s - t) by ring, abs_mul, hσ1, one_mul]
    rw [e]
    apply min_eq_left
    have : |s - t| ≤ |a.1 - b.1| := by
      rw [abs_le]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
    linarith [hab, hd]

/-- On a side of length `< π`, a geodesic point is at the right real distances from the ends. -/
theorem truncI_side_pt {c : ℝ → TruncI} {x y : TruncI} (hc : IsGeodesicPath c x y)
    (hlt : dist x y < Real.pi) {r : ℝ} (hr : r ∈ Icc 0 (dist x y)) :
    |(c r).1 - x.1| = r ∧ |(c r).1 - y.1| = dist x y - r := by
  obtain ⟨h0, h1, hd⟩ := hc
  have hz : (0 : ℝ) ∈ Icc 0 (dist x y) := ⟨le_refl _, dist_nonneg⟩
  have hl : dist x y ∈ Icc 0 (dist x y) := ⟨dist_nonneg, le_refl _⟩
  have e0 := hd r hr 0 hz
  have e1 := hd r hr (dist x y) hl
  rw [h0] at e0; rw [h1] at e1
  rw [sub_zero, abs_of_nonneg hr.1] at e0
  rw [abs_sub_comm, abs_of_nonneg (by linarith [hr.2])] at e1
  have hr0 : dist (c r) x < Real.pi := by rw [e0]; linarith [hr.2]
  have hr1 : dist (c r) y < Real.pi := by rw [e1]; linarith [hr.1]
  rw [truncI_dist_eq hr0] at e0
  rw [truncI_dist_eq hr1] at e1
  exact ⟨e0, e1⟩

theorem sph_self (A : S2) : sphDist A A = 0 := by
  unfold sphDist
  apply InnerProductGeometry.angle_self
  intro h
  have := A.2
  rw [mem_sphere_zero_iff_norm, h, norm_zero] at this
  exact zero_ne_one this

/-- **`TruncI` is CAT(1).** -/
theorem truncI_CAT1 : IsCAT1 TruncI := by
  refine ⟨truncI_geodesic, ?_⟩
  intro T hper v hv i j s t hs ht x y hx hy
  set V : Fin 3 → ℝ := fun k => (T.vtx k).1 with hV
  have l0 : T.sideLength 0 = dist (T.vtx 0) (T.vtx 1) := rfl
  have l1 : T.sideLength 1 = dist (T.vtx 1) (T.vtx 2) := rfl
  have l2 : T.sideLength 2 = dist (T.vtx 2) (T.vtx 0) := rfl
  have hper' : T.sideLength 0 + T.sideLength 1 + T.sideLength 2 < 2 * Real.pi := hper
  have t0 : T.sideLength 0 ≤ T.sideLength 1 + T.sideLength 2 := by
    rw [l0, l1, l2]
    linarith [dist_triangle (T.vtx 0) (T.vtx 2) (T.vtx 1), dist_comm (T.vtx 0) (T.vtx 2),
      dist_comm (T.vtx 2) (T.vtx 1)]
  have t1 : T.sideLength 1 ≤ T.sideLength 2 + T.sideLength 0 := by
    rw [l0, l1, l2]
    linarith [dist_triangle (T.vtx 1) (T.vtx 0) (T.vtx 2), dist_comm (T.vtx 1) (T.vtx 0),
      dist_comm (T.vtx 0) (T.vtx 2)]
  have t2 : T.sideLength 2 ≤ T.sideLength 0 + T.sideLength 1 := by
    rw [l0, l1, l2]
    linarith [dist_triangle (T.vtx 2) (T.vtx 1) (T.vtx 0), dist_comm (T.vtx 2) (T.vtx 1),
      dist_comm (T.vtx 1) (T.vtx 0)]
  have hside_lt : ∀ k : Fin 3, T.sideLength k < Real.pi := by
    intro k
    fin_cases k
    · show T.sideLength 0 < Real.pi; linarith
    · show T.sideLength 1 < Real.pi; linarith
    · show T.sideLength 2 < Real.pi; linarith
  have hVd : ∀ k : Fin 3, |V k - V (k + 1)| = T.sideLength k := by
    intro k
    exact (truncI_dist_eq (hside_lt k)).symm
  -- side points
  have hpt : ∀ (k : Fin 3) (r : ℝ), r ∈ Icc 0 (T.sideLength k) →
      |(T.side k r).1 - V k| = r ∧ |(T.side k r).1 - V (k + 1)| = T.sideLength k - r :=
    fun k r hr => truncI_side_pt (T.side_isGeodesic k) (hside_lt k) hr
  -- vertex distances on the sphere
  have hcomm0 : ∀ A B : S2, sphDist A B = sphDist B A :=
    fun A B => InnerProductGeometry.angle_comm _ _
  have hv' : ∀ k : Fin 3, sphDist (v k) (v (k + 1)) = |V k - V (k + 1)| :=
    fun k => (hv k).trans (hVd k).symm
  have hfin : ∀ a b : Fin 3, a ≠ b → b ≠ a + 1 → a = b + 1 := by decide
  have hvv : ∀ a b : Fin 3, sphDist (v a) (v b) = |V a - V b| := by
    intro a b
    by_cases hab : a = b
    · subst hab; rw [sub_self, abs_zero]; exact sph_self _
    by_cases h1 : b = a + 1
    · subst h1; exact hv' a
    · obtain rfl := hfin a b hab h1
      rw [hcomm0, abs_sub_comm]; exact hv' b
  have htri : ∀ A B C : S2, sphDist A C ≤ sphDist A B + sphDist B C :=
    fun A B C => unitAngleTriangle A B C
  have hcomm : ∀ A B : S2, sphDist A B = sphDist B A :=
    fun A B => InnerProductGeometry.angle_comm _ _
  -- extreme vertices
  obtain ⟨L, hL⟩ : ∃ L : Fin 3, ∀ k, V L ≤ V k := by
    obtain ⟨L, -, hL⟩ := Finset.exists_min_image Finset.univ V Finset.univ_nonempty
    exact ⟨L, fun k => hL k (Finset.mem_univ k)⟩
  obtain ⟨R, hR⟩ : ∃ R : Fin 3, ∀ k, V k ≤ V R := by
    obtain ⟨R, -, hR⟩ := Finset.exists_max_image Finset.univ V Finset.univ_nonempty
    exact ⟨R, fun k => hR k (Finset.mem_univ k)⟩
  -- distances from the extreme vertices to comparison points
  have hKL : ∀ (k : Fin 3) (r : ℝ) (z : S2), r ∈ Icc 0 (T.sideLength k) →
      T.IsComparisonPoint sphDist v k r z → sphDist (v L) z ≤ (T.side k r).1 - V L := by
    intro k r z hr hz
    obtain ⟨e1, e2⟩ := hpt k r hr
    obtain ⟨z1, z2⟩ := hz
    have hlen := hVd k
    by_cases h : V k ≤ (T.side k r).1
    · calc sphDist (v L) z ≤ sphDist (v L) (v k) + sphDist (v k) z := htri _ _ _
        _ = (V k - V L) + r := by rw [hvv, z1, abs_sub_comm, abs_of_nonneg (by linarith [hL k])]
        _ = _ := by rw [abs_of_nonneg (by linarith)] at e1; linarith
    · push_neg at h
      have h' : V (k + 1) ≤ (T.side k r).1 := by
        by_contra hc
        push_neg at hc
        rw [abs_of_nonpos (by linarith)] at e1
        rw [abs_of_nonpos (by linarith)] at e2
        rcases le_total (V k) (V (k + 1)) with h3 | h3
        · rw [abs_of_nonpos (by linarith)] at hlen; linarith [hr.1, hr.2]
        · rw [abs_of_nonneg (by linarith)] at hlen; linarith [hr.1, hr.2]
      calc sphDist (v L) z ≤ sphDist (v L) (v (k + 1)) + sphDist (v (k + 1)) z := htri _ _ _
        _ = (V (k + 1) - V L) + (T.sideLength k - r) := by
          rw [hvv, hcomm (v (k + 1)), z2, abs_sub_comm, abs_of_nonneg (by linarith [hL (k + 1)])]
        _ = _ := by rw [abs_of_nonneg (by linarith)] at e2; linarith
  have hKR : ∀ (k : Fin 3) (r : ℝ) (z : S2), r ∈ Icc 0 (T.sideLength k) →
      T.IsComparisonPoint sphDist v k r z → sphDist z (v R) ≤ V R - (T.side k r).1 := by
    intro k r z hr hz
    obtain ⟨e1, e2⟩ := hpt k r hr
    obtain ⟨z1, z2⟩ := hz
    have hlen := hVd k
    by_cases h : (T.side k r).1 ≤ V k
    · calc sphDist z (v R) ≤ sphDist z (v k) + sphDist (v k) (v R) := htri _ _ _
        _ = r + (V R - V k) := by
          rw [hcomm z, z1, hvv, abs_sub_comm, abs_of_nonneg (by linarith [hR k])]
        _ = _ := by rw [abs_of_nonpos (by linarith)] at e1; linarith
    · push_neg at h
      have h' : (T.side k r).1 ≤ V (k + 1) := by
        by_contra hc
        push_neg at hc
        rw [abs_of_nonneg (by linarith)] at e1
        rw [abs_of_nonneg (by linarith)] at e2
        rcases le_total (V k) (V (k + 1)) with h3 | h3
        · rw [abs_of_nonpos (by linarith)] at hlen; linarith [hr.1, hr.2]
        · rw [abs_of_nonneg (by linarith)] at hlen; linarith [hr.1, hr.2]
      calc sphDist z (v R) ≤ sphDist z (v (k + 1)) + sphDist (v (k + 1)) (v R) := htri _ _ _
        _ = (T.sideLength k - r) + (V R - V (k + 1)) := by
          rw [z2, hvv, abs_sub_comm, abs_of_nonneg (by linarith [hR (k + 1)])]
        _ = _ := by rw [abs_of_nonpos (by linarith)] at e2; linarith
  have hLR : sphDist (v L) (v R) = V R - V L := by
    rw [hvv, abs_sub_comm, abs_of_nonneg (by linarith [hL R])]
  -- the comparison inequality
  have key : |(T.side i s).1 - (T.side j t).1| ≤ sphDist x y := by
    have a1 := hKL i s x hs hx
    have a2 := hKR j t y ht hy
    have b1 := hKL j t y ht hy
    have b2 := hKR i s x hs hx
    have c1 : sphDist (v L) (v R) ≤ sphDist (v L) x + sphDist x y + sphDist y (v R) := by
      linarith [htri (v L) y (v R), htri (v L) x y]
    have c2 : sphDist (v L) (v R) ≤ sphDist (v L) y + sphDist y x + sphDist x (v R) := by
      linarith [htri (v L) x (v R), htri (v L) y x]
    rw [hcomm y x] at c2
    rw [abs_le]
    constructor <;> linarith
  calc dist (T.side i s) (T.side j t) = min |(T.side i s).1 - (T.side j t).1| Real.pi := rfl
    _ ≤ |(T.side i s).1 - (T.side j t).1| := min_le_left _ _
    _ ≤ sphDist x y := key

/-- **The sector cone**: the Euclidean cone over `TruncI` exists and is CAT(0). -/
theorem sectorCone : ∃ (K : Type) (_ : MetricSpace K) (ι : ℝ → TruncI → K),
    IsEuclideanCone ι ∧ IsCAT0 K := by
  obtain ⟨K, hK, ι, hι⟩ := cone_exists_proof TruncI truncI_diam
  exact ⟨K, hK, ι, hι, cone_CAT0_of_CAT1 truncI_CAT1 truncI_diam hι⟩

end CapsetPaper.PartII.Maj

end
