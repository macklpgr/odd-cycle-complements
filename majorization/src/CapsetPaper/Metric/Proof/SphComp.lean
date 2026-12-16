/-
Adapted on 16 Dec 2026 for Lean 4.24 from Tejasvi Singh Tomar's
euclidean-prices-tensors-graphs, anc/lean, 9f03cecf86ec89d913babc70d65d04c19db5d66b.
Apache License 2.0. See upstream/LICENSE. Changes described in README.md.
-/
import CapsetPaper.Metric.Proof.CAT1Basic

/-!
# The spherical Stewart inequality in CAT(1) spaces

`cat1_sph_stewart`: in a CAT(1) space, for a geodesic `σ` from `v` to `w` of length
`θ ∈ (0, π)`, a point `u` with `A = d(u,v)`, `B = d(u,w)`, `A + B + θ < 2π`, and `a ∈ [0, θ]`:
`sin θ · cos d(u, σ a) ≥ sin(θ - a) cos A + sin a cos B`.

Proof: the comparison triangle in `S²` is `v̄ = (1,0,0)`, `w̄ = (cos θ, sin θ, 0)`,
`ū = (cos A, x, y)` with `x = (cos B - cos A cos θ)/sin θ`, `y = √(1 - cos² A - x²)` (the
radicand is `≥ 0` by the spherical triangle inequalities, `sph_gram_nonneg`); the comparison
point of `σ a` is `(cos a, sin a, 0)`, and `sin θ ⟨(cos a, sin a, 0), ū⟩` is the right-hand side.
-/

section

namespace CapsetPaper.Geom

open Set

universe u

/-- The Gram condition of a spherical triangle with sides `A, B, θ` (`θ ∈ (0, π)`). -/
theorem sph_gram_nonneg {A B θ : ℝ} (hA0 : 0 ≤ A) (hAπ : A ≤ Real.pi) (hB0 : 0 ≤ B)
    (hBπ : B ≤ Real.pi) (hθ0 : 0 < θ) (hθπ : θ < Real.pi) (hBl : |A - θ| ≤ B) (hBu : B ≤ A + θ)
    (hper : A + B + θ < 2 * Real.pi) :
    (Real.cos B - Real.cos A * Real.cos θ) ^ 2 ≤ (Real.sin A * Real.sin θ) ^ 2 := by
  have hsA : 0 ≤ Real.sin A := Real.sin_nonneg_of_nonneg_of_le_pi hA0 hAπ
  have hsθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
  have h1 : Real.cos B ≤ Real.cos (A - θ) := by
    rw [← Real.cos_abs (A - θ)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hBπ hBl
  have h2 : Real.cos (A + θ) ≤ Real.cos B := by
    rcases le_total (A + θ) Real.pi with h | h
    · exact Real.cos_le_cos_of_nonneg_of_le_pi hB0 h hBu
    · have e : Real.cos (A + θ) = Real.cos (2 * Real.pi - (A + θ)) := by
        rw [Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi]; ring
      rw [e]
      exact Real.cos_le_cos_of_nonneg_of_le_pi hB0 (by linarith) (by linarith)
  rw [Real.cos_sub] at h1
  rw [Real.cos_add] at h2
  exact sq_le_sq' (by linarith) (by linarith)

/-- **Spherical Stewart inequality** from CAT(1) comparison. -/
theorem cat1_sph_stewart {Z : Type u} [MetricSpace Z] (hZ : IsCAT1 Z) {u v w : Z}
    {σ : ℝ → Z} (hσ : IsGeodesicPath σ v w) (hθ0 : 0 < dist v w) (hθπ : dist v w < Real.pi)
    (hper : dist u v + dist u w + dist v w < 2 * Real.pi) {a : ℝ}
    (ha : a ∈ Icc (0 : ℝ) (dist v w)) :
    Real.sin (dist v w) * Real.cos (dist u (σ a)) ≥
      Real.sin (dist v w - a) * Real.cos (dist u v) + Real.sin a * Real.cos (dist u w) := by
  set θ := dist v w with hθ
  set A := dist u v with hA
  set B := dist u w with hB
  have hA0 : 0 ≤ A := dist_nonneg
  have hB0 : 0 ≤ B := dist_nonneg
  -- triangle inequalities
  have t1 : A ≤ B + θ := by
    have := dist_triangle u w v; rw [dist_comm w v] at this; linarith
  have t2 : B ≤ A + θ := dist_triangle u v w
  have t3 : θ ≤ A + B := by
    have := dist_triangle v u w; rw [dist_comm v u] at this; linarith
  have hAπ : A < Real.pi := by linarith
  have hBπ : B < Real.pi := by linarith
  have hsθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
  -- the comparison triangle in `S²`
  set x := (Real.cos B - Real.cos A * Real.cos θ) / Real.sin θ with hx
  have hgram := sph_gram_nonneg hA0 hAπ.le hB0 hBπ.le hθ0 hθπ
    (abs_le.2 ⟨by linarith, by linarith⟩) t2 (by linarith)
  have hrad : 0 ≤ 1 - Real.cos A ^ 2 - x ^ 2 := by
    have hsA2 : Real.sin A ^ 2 = 1 - Real.cos A ^ 2 := by rw [← Real.sin_sq_add_cos_sq A]; ring
    have : x ^ 2 * Real.sin θ ^ 2 = (Real.cos B - Real.cos A * Real.cos θ) ^ 2 := by
      rw [hx, div_pow]; field_simp
    nlinarith [mul_pos hsθ hsθ]
  set yy := Real.sqrt (1 - Real.cos A ^ 2 - x ^ 2) with hyy
  have hyy2 : yy ^ 2 = 1 - Real.cos A ^ 2 - x ^ 2 := Real.sq_sqrt hrad
  have hunit : Real.cos A ^ 2 + x ^ 2 + yy ^ 2 = 1 := by rw [hyy2]; ring
  let ub : S2 := sphPt (Real.cos A) x yy hunit
  -- geodesic sides `w → u` and `u → v`
  obtain ⟨g1, hg1⟩ := hZ.1 w u (by rw [dist_comm]; exact hBπ)
  obtain ⟨g2, hg2⟩ := hZ.1 u v hAπ
  let T : GeodesicTriangle Z :=
    { vtx := ![v, w, u]
      side := ![σ, g1, g2]
      side_isGeodesic := by
        intro i
        fin_cases i
        · exact hσ
        · exact hg1
        · exact hg2 }
  have hlen0 : T.sideLength 0 = θ := rfl
  have hlen1 : T.sideLength 1 = B := by show dist w u = B; rw [dist_comm]
  have hlen2 : T.sideLength 2 = A := rfl
  have hperT : T.perimeter < 2 * Real.pi := by
    unfold GeodesicTriangle.perimeter; rw [hlen0, hlen1, hlen2]; linarith
  let vb : Fin 3 → S2 := ![eqPt 0, eqPt θ, ub]
  -- distances in `S²`
  have dvw : sphDist (eqPt 0) (eqPt θ) = θ := by
    rw [sphDist_eqPt (abs_nonneg _) (by rw [zero_sub, abs_neg, abs_of_pos hθ0]; exact hθπ.le),
      zero_sub, abs_neg, abs_of_pos hθ0]
  have dwu : sphDist (eqPt θ) ub = B := by
    unfold eqPt
    rw [sphDist_sphPt, zero_mul, add_zero]
    have : Real.cos θ * Real.cos A + Real.sin θ * x = Real.cos B := by
      rw [hx]; field_simp; ring
    rw [this, Real.arccos_cos hB0 hBπ.le]
  have duv : sphDist ub (eqPt 0) = A := by
    unfold eqPt
    rw [sphDist_sphPt, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, mul_zero, add_zero,
      add_zero, Real.arccos_cos hA0 hAπ.le]
  have duu : sphDist ub ub = 0 := by
    rw [sphDist_sphPt]
    have : Real.cos A * Real.cos A + x * x + yy * yy = 1 := by rw [← hunit]; ring
    rw [this, Real.arccos_one]
  have hvb : T.IsComparisonTriangle sphDist vb := by
    intro i
    fin_cases i
    · show sphDist (eqPt 0) (eqPt θ) = T.sideLength 0; rw [dvw, hlen0]
    · show sphDist (eqPt θ) ub = T.sideLength 1; rw [dwu, hlen1]
    · show sphDist ub (eqPt 0) = T.sideLength 2; rw [duv, hlen2]
  have hpa : T.IsComparisonPoint sphDist vb 0 a (eqPt a) := by
    refine ⟨?_, ?_⟩
    · show sphDist (eqPt 0) (eqPt a) = a
      rw [sphDist_eqPt (abs_nonneg _) (by rw [zero_sub, abs_neg, abs_of_nonneg ha.1]; linarith [ha.2]),
        zero_sub, abs_neg, abs_of_nonneg ha.1]
    · show sphDist (eqPt a) (eqPt θ) = T.sideLength 0 - a
      rw [sphDist_eqPt (abs_nonneg _) (by rw [abs_sub_comm, abs_of_nonneg (by linarith [ha.2])]; linarith [ha.1]),
        abs_sub_comm, abs_of_nonneg (by linarith [ha.2]), hlen0]
  have hpu : T.IsComparisonPoint sphDist vb 2 0 ub := by
    refine ⟨?_, ?_⟩
    · show sphDist ub ub = 0; exact duu
    · show sphDist ub (eqPt 0) = T.sideLength 2 - 0; rw [duv, hlen2, sub_zero]
  have key := hZ.2 T hperT vb hvb 0 2 a 0 (by rw [hlen0]; exact ha)
    (by rw [hlen2]; exact ⟨le_refl _, hA0⟩) (eqPt a) ub hpa hpu
  -- `d(σ a, u) ≤ arccos q`
  have hside2 : T.side 2 0 = u := hg2.1
  have hside0 : T.side 0 a = σ a := rfl
  rw [hside0, hside2] at key
  have hq : sphDist (eqPt a) ub = Real.arccos (Real.cos a * Real.cos A + Real.sin a * x) := by
    unfold eqPt
    rw [sphDist_sphPt, zero_mul, add_zero]
  rw [hq] at key
  set q := Real.cos a * Real.cos A + Real.sin a * x with hqdef
  have hq1 : q ^ 2 ≤ 1 := by
    have e : (Real.cos a ^ 2 + Real.sin a ^ 2) * (Real.cos A ^ 2 + x ^ 2) - q ^ 2 =
        (Real.cos a * x - Real.sin a * Real.cos A) ^ 2 := by rw [hqdef]; ring
    rw [Real.cos_sq_add_sin_sq, one_mul] at e
    have h2 := sq_nonneg (Real.cos a * x - Real.sin a * Real.cos A)
    have h3 := sq_nonneg yy
    linarith
  have hqabs : |q| ≤ 1 := sq_le_one_iff_abs_le_one q |>.1 hq1
  have hqm : -1 ≤ q := (abs_le.1 hqabs).1
  have hqp : q ≤ 1 := (abs_le.1 hqabs).2
  have hcos : q ≤ Real.cos (dist u (σ a)) := by
    rw [dist_comm]
    have := Real.cos_le_cos_of_nonneg_of_le_pi dist_nonneg (Real.arccos_le_pi _) key
    rwa [Real.cos_arccos hqm hqp] at this
  -- `sin θ · q` is the right-hand side
  have hid : Real.sin θ * q = Real.sin (θ - a) * Real.cos A + Real.sin a * Real.cos B := by
    rw [hqdef, hx, Real.sin_sub]; field_simp; ring
  rw [← hid]
  exact mul_le_mul_of_nonneg_left hcos hsθ.le

end CapsetPaper.Geom

end

#print axioms CapsetPaper.Geom.cat1_sph_stewart
