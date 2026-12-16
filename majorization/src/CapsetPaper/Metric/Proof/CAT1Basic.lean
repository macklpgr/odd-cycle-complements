/-
Adapted on 16 Dec 2026 for Lean 4.24 from Tejasvi Singh Tomar's
euclidean-prices-tensors-graphs, anc/lean, 9f03cecf86ec89d913babc70d65d04c19db5d66b.
Apache License 2.0. See upstream/LICENSE. Changes described in README.md.
-/
import CapsetPaper.Metric.Proof.RTree
import CapsetPaper.Metric.Proof.Angle

/-!
# CAT(1) basics: unique geodesics below `π`

* Points of `S² ⊂ ℝ³` from coordinates (`sphPt`) and their angular distance (`sphDist_sphPt`).
* `CAT1_unique_geodesic_proof : CAT1_unique_geodesic` [BH, II.1.4(2)]: two geodesics `c, c'`
  from `x` to `y` with `d(x,y) = L < π` agree: the geodesic triangle `(x, y, c'(t))` with sides
  `c`, `c'` reversed has perimeter `2L < 2π` and a degenerate comparison triangle on a great
  circle, in which `c(t)` and the vertex `c'(t)` have the same comparison point.
-/

section

namespace CapsetPaper.Geom

open Set

universe u

/-- The point `(a, b, c)` of `ℝ³`. -/
noncomputable def pt3 (a b c : ℝ) : E3 := !₂[a, b, c]

theorem inner_pt3 (a b c a' b' c' : ℝ) :
    inner ℝ (pt3 a b c) (pt3 a' b' c') = a * a' + b * b' + c * c' := by
  simp only [pt3, PiLp.inner_apply, Fin.sum_univ_three]
  simp [mul_comm]

theorem norm_pt3 (a b c : ℝ) : ‖pt3 a b c‖ = Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp [pt3]

/-- A point of the unit sphere `S²` from coordinates with `a² + b² + c² = 1`. -/
noncomputable def sphPt (a b c : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) : S2 :=
  ⟨pt3 a b c, by rw [mem_sphere_zero_iff_norm, norm_pt3, h, Real.sqrt_one]⟩

theorem sphDist_sphPt {a b c a' b' c' : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 = 1)
    (h' : a' ^ 2 + b' ^ 2 + c' ^ 2 = 1) :
    sphDist (sphPt a b c h) (sphPt a' b' c' h') = Real.arccos (a * a' + b * b' + c * c') := by
  unfold sphDist InnerProductGeometry.angle
  simp only [sphPt]
  rw [inner_pt3, norm_pt3, norm_pt3, h, h', Real.sqrt_one, mul_one, div_one]

/-- The point of the equator at angle `θ`. -/
noncomputable def eqPt (θ : ℝ) : S2 :=
  sphPt (Real.cos θ) (Real.sin θ) 0 (by rw [sq (0 : ℝ), mul_zero, add_zero, Real.cos_sq_add_sin_sq])

/-- Angular distance of equator points: `|θ - θ'|` for `θ, θ'` with `|θ - θ'| ≤ π`. -/
theorem sphDist_eqPt {θ θ' : ℝ} (h0 : 0 ≤ |θ - θ'|) (hπ : |θ - θ'| ≤ Real.pi) :
    sphDist (eqPt θ) (eqPt θ') = |θ - θ'| := by
  unfold eqPt
  rw [sphDist_sphPt, mul_zero, add_zero, ← Real.cos_sub, ← Real.cos_abs,
    Real.arccos_cos h0 hπ]

/-- **In a CAT(1) space, points at distance `< π` are joined by a unique geodesic**
[BH, II.1.4(2)]. -/
theorem CAT1_unique_geodesic_proof : CAT1_unique_geodesic.{u} := by
  intro X _ hX x y hxy c c' hc hc' t ht
  set L := dist x y with hL
  have hL0 : 0 ≤ L := dist_nonneg
  -- the reversed pieces of `c'`
  have hdt : dist x (c' t) = t := hc'.dist_start ht
  have hdt' : dist (c' t) y = L - t := hc'.dist_end ht
  have hside1 : IsGeodesicPath (fun s => c' (L - s)) y (c' t) := by
    refine ⟨by simp only [sub_zero]; exact hc'.2.1, ?_, ?_⟩
    · rw [dist_comm, hdt']; simp only [sub_sub_cancel]
    · intro a ha b hb
      rw [dist_comm, hdt'] at ha hb
      rw [hc'.2.2 (L - a) ⟨by linarith [ha.2, ht.1], by linarith [ha.1]⟩ (L - b)
        ⟨by linarith [hb.2, ht.1], by linarith [hb.1]⟩]
      rw [show L - a - (L - b) = -(a - b) by ring, abs_neg]
  have hside2 : IsGeodesicPath (fun s => c' (t - s)) (c' t) x := by
    refine ⟨by simp only [sub_zero], ?_, ?_⟩
    · show c' (t - dist (c' t) x) = x
      rw [dist_comm, hdt, sub_self]; exact hc'.1
    · intro a ha b hb
      rw [dist_comm, hdt] at ha hb
      rw [hc'.2.2 (t - a) ⟨by linarith [ha.2], by linarith [ha.1, ht.2]⟩ (t - b)
        ⟨by linarith [hb.2], by linarith [hb.1, ht.2]⟩]
      rw [show t - a - (t - b) = -(a - b) by ring, abs_neg]
  let T : GeodesicTriangle X :=
    { vtx := ![x, y, c' t]
      side := ![c, fun s => c' (L - s), fun s => c' (t - s)]
      side_isGeodesic := by
        intro i
        fin_cases i
        · exact hc
        · exact hside1
        · exact hside2 }
  have hlen0 : T.sideLength 0 = L := rfl
  have hlen1 : T.sideLength 1 = L - t := by
    show dist y (c' t) = L - t; rw [dist_comm]; exact hdt'
  have hlen2 : T.sideLength 2 = t := by
    show dist (c' t) x = t; rw [dist_comm]; exact hdt
  have hper : T.perimeter < 2 * Real.pi := by
    unfold GeodesicTriangle.perimeter
    rw [hlen0, hlen1, hlen2]; linarith
  -- the degenerate comparison triangle on the equator
  have hcomp := hX.2 T hper
  have ht0 : 0 ≤ t := ht.1
  have htL : t ≤ L := ht.2
  have hLπ : L ≤ Real.pi := hxy.le
  let v : Fin 3 → S2 := ![eqPt 0, eqPt L, eqPt t]
  have hv : T.IsComparisonTriangle sphDist v := by
    intro i
    fin_cases i
    · show sphDist (eqPt 0) (eqPt L) = T.sideLength 0
      rw [sphDist_eqPt (abs_nonneg _) (by rw [zero_sub, abs_neg, abs_of_nonneg hL0]; exact hLπ),
        zero_sub, abs_neg, abs_of_nonneg hL0, hlen0]
    · show sphDist (eqPt L) (eqPt t) = T.sideLength 1
      rw [sphDist_eqPt (abs_nonneg _) (by rw [abs_of_nonneg (by linarith)]; linarith),
        abs_of_nonneg (by linarith), hlen1]
    · show sphDist (eqPt t) (eqPt 0) = T.sideLength 2
      rw [sphDist_eqPt (abs_nonneg _) (by rw [sub_zero, abs_of_nonneg ht0]; linarith),
        sub_zero, abs_of_nonneg ht0, hlen2]
  have hp0 : T.IsComparisonPoint sphDist v 0 t (eqPt t) := by
    refine ⟨?_, ?_⟩
    · show sphDist (eqPt 0) (eqPt t) = t
      rw [sphDist_eqPt (abs_nonneg _) (by rw [zero_sub, abs_neg, abs_of_nonneg ht0]; linarith),
        zero_sub, abs_neg, abs_of_nonneg ht0]
    · show sphDist (eqPt t) (eqPt L) = T.sideLength 0 - t
      rw [sphDist_eqPt (abs_nonneg _) (by rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith),
        abs_sub_comm, abs_of_nonneg (by linarith), hlen0]
  have hp2 : T.IsComparisonPoint sphDist v 2 0 (eqPt t) := by
    refine ⟨?_, ?_⟩
    · show sphDist (eqPt t) (eqPt t) = 0
      rw [sphDist_eqPt (abs_nonneg _) (by rw [sub_self, abs_zero]; exact Real.pi_pos.le),
        sub_self, abs_zero]
    · show sphDist (eqPt t) (eqPt 0) = T.sideLength 2 - 0
      rw [sphDist_eqPt (abs_nonneg _) (by rw [sub_zero, abs_of_nonneg ht0]; linarith),
        sub_zero, abs_of_nonneg ht0, hlen2, sub_zero]
  have key := hcomp v hv 0 2 t 0 (by rw [hlen0]; exact ht) (by rw [hlen2]; exact ⟨le_refl _, ht0⟩)
    (eqPt t) (eqPt t) hp0 hp2
  have hzero : sphDist (eqPt t) (eqPt t) = 0 := by
    rw [sphDist_eqPt (abs_nonneg _) (by rw [sub_self, abs_zero]; exact Real.pi_pos.le), sub_self,
      abs_zero]
  rw [hzero] at key
  have : dist (c t) (c' t) = 0 := by
    have h := le_antisymm key dist_nonneg
    simpa [T] using h
  exact dist_eq_zero.1 this

end CapsetPaper.Geom

end

#print axioms CapsetPaper.Geom.CAT1_unique_geodesic_proof
