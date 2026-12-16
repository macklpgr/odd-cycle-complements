/-
Adapted on 16 Dec 2026 for Lean 4.24 from Tejasvi Singh Tomar's
euclidean-prices-tensors-graphs, anc/lean, 9f03cecf86ec89d913babc70d65d04c19db5d66b.
Apache License 2.0. See upstream/LICENSE. Changes described in README.md.
-/
import CapsetPaper.Metric.Proof.CAT0Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Lemma S: CAT(0) Stewart against a planar comparison (Proposition 10.4, majorization)

If a point `v` of a CAT(0) space is at most as far from the ends of a geodesic `[a, b]` as a planar
point `V` is from the ends of a segment `[A, B]` of the same length, then `v` is at most as far from
each point of `[a, b]` as `V` is from the corresponding point of `[A, B]` (`cat0_stewart` and the
Euclidean Stewart identity).  Applied twice it compares points on two sides.
-/

section

namespace CapsetPaper.PartII.Maj

open Set Geom

/-- `‖z‖² = re² + im²`. -/
theorem norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

/-- The **Euclidean Stewart identity**. -/
theorem stewart_C (V A B : ℂ) (t : ℝ) :
    ‖V - (A + t * (B - A))‖ ^ 2 =
      (1 - t) * ‖V - A‖ ^ 2 + t * ‖V - B‖ ^ 2 - t * (1 - t) * ‖A - B‖ ^ 2 := by
  simp only [norm_sq_eq, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.sub_im, Complex.add_im, Complex.mul_im]
  ring

/-- `x ≤ y` from `x² ≤ y²` for `y ≥ 0`. -/
theorem le_of_sq_le_sq' {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y :=
  abs_le_of_sq_le_sq' h hy |>.2

/-- **Lemma S.** -/
theorem lemmaS {X : Type*} [MetricSpace X] (hX : IsCAT0 X) {a b v : X} {c : ℝ → X}
    (hc : IsGeodesicPath c a b) {A B V : ℂ} (hAB : ‖A - B‖ = dist a b)
    (hVA : dist v a ≤ ‖V - A‖) (hVB : dist v b ≤ ‖V - B‖) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist v (c (t * dist a b)) ≤ ‖V - (A + t * (B - A))‖ := by
  have hS := cat0_stewart X hX a b v c hc t ht
  have hE := stewart_C V A B t
  have h1 : dist v a ^ 2 ≤ ‖V - A‖ ^ 2 := pow_le_pow_left₀ dist_nonneg hVA 2
  have h2 : dist v b ^ 2 ≤ ‖V - B‖ ^ 2 := pow_le_pow_left₀ dist_nonneg hVB 2
  have ht0 : 0 ≤ t := ht.1
  have ht1 : 0 ≤ 1 - t := by linarith [ht.2]
  apply le_of_sq_le_sq' (norm_nonneg _)
  rw [hE, hAB]
  nlinarith [mul_le_mul_of_nonneg_left h1 ht1, mul_le_mul_of_nonneg_left h2 ht0]

end CapsetPaper.PartII.Maj

end
