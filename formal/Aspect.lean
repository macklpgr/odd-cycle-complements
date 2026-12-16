import Principal
import Bessel
import Variation

/-! # Aspect ratio from the angular second moment -/
open Finset
open scoped Fin.NatCast
noncomputable section
namespace OddCycle
variable {n : ℕ} [NeZero n] {p : Fin n → Plane} (F : Frame p)

theorem span_nonneg (v : Fin n → ℝ) : 0 ≤ span v :=
  sub_nonneg.mpr ((value_bounds v 0).1.trans (value_bounds v 0).2)

theorem Frame.span_eq (hp : BoundaryOrder p) (Z : Coord) (g : Fin n → ℝ)
    (dg : ∀ i, length p i * g i = Z (p (i+1)) - Z (p i)) :
    2 * span (fun i => Z (p i)) = perimeter p * avg F.w (fun i => |g i|) := by
  rw [← variation _ (hp Z),avg,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← dg,abs_mul,abs_of_nonneg (show 0 ≤ length p i from dist_nonneg),
    ← mul_assoc,F.mass]

theorem Frame.horizontal (hp : BoundaryOrder p) :
    perimeter p * (1-F.η) ≤ 2 * span (fun i => F.X (p i)) := by
  rw [F.span_eq hp F.X F.x F.dx,← F.axes.xx]
  apply mul_le_mul_of_nonneg_left _ F.pos.le
  apply avg_mono F.axes.pos
  intro i
  have hx : |F.x i| ≤ 1 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [sq_abs]
    linarith only [F.axes.unit i,sq_nonneg (F.y i)]
  simpa only [← sq,sq_abs,mul_one] using
    mul_le_mul_of_nonneg_left hx (abs_nonneg (F.x i))

theorem Frame.span_pos (hp : BoundaryOrder p) : 0 < span (fun i => F.X (p i)) := by
  have ht := mul_pos F.pos (show 0 < 1-F.η by linarith only [F.axes.hi])
  linarith only [F.horizontal hp,ht]

theorem Frame.vertical (hp : BoundaryOrder p) :
    (2 * span (fun i => F.Y (p i)))^2 ≤ (perimeter p)^2 * F.η := by
  rw [F.span_eq hp F.Y F.y F.dy,mul_pow]
  exact mul_le_mul_of_nonneg_left F.axes.width.2 (sq_nonneg _)

theorem Frame.aspect (hp : BoundaryOrder p) (k H : ℝ) (hη : F.η ≤ H)
    (hH : H ≤ 1) (hK : 4*k^2*H ≤ (1-H)^2) :
    k * span (fun i => F.Y (p i)) ≤ span (fun i => F.X (p i)) / 2 := by
  have h₁ := (F.vertical hp).trans (mul_le_mul_of_nonneg_left hη (sq_nonneg _))
  have h₂ := (mul_le_mul_of_nonneg_left (sub_le_sub_left hη 1) F.pos.le).trans (F.horizontal hp)
  have h₃ : 4 * (k * span (fun i => F.Y (p i))) ≤ perimeter p * (1-H) := by
    apply le_of_sq_le_sq _ (mul_nonneg F.pos.le (sub_nonneg.mpr hH))
    linarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg k),
      mul_le_mul_of_nonneg_left hK (sq_nonneg (perimeter p))]
  linarith only [h₂,h₃]

#print axioms Frame.aspect
end OddCycle
