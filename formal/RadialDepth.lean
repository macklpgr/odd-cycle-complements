import ArcTilt
import ShortAspect

/-!
# Two simultaneous radial depths at a projected maximum

M and W are the complete horizontal and vertical spans. The chosen peak is
at horizontal depth X ≥ M/2. Its distance from the nearer horizontal supporting
line is d. The proof uses the more distant line to control the direction signs.
-/
open Finset
open scoped Fin.NatCast
noncomputable section
namespace OddCycle
open Support

theorem radial_algebra (S M W X d r : ℝ) (hS : 0 ≤ S) (hM : 0 ≤ M)
    (hrect : (2*M)^2 + (2*W)^2 ≤ S^2)
    (hx : M/2 ≤ X) (hd : d ≤ W/2) (hr : 1/13 ≤ r) (hr' : r ≤ 1/2)
    (hlin : S*r ≤ 40/41*(2*M) - 73/41*(2*W) - 2*(r+9/41)*(W-2*d)) :
    W + r*Real.sqrt (X^2+(W-d)^2) ≤ Real.sqrt (X^2+d^2) := by
  have hS₁ : M ≤ S/2 := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [hrect,sq_nonneg W]
  have hS₂ : W ≤ S/2 := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [hrect,sq_nonneg M]
  let Q := S/4 + W/2-d
  have hQ : M/2 ≤ Q := by dsimp only [Q]; linarith only [hd,hS₁]
  have hb : (M/2)^2+(W-d)^2 ≤ Q^2 := by
    dsimp only [Q]
    linarith only [hrect, mul_nonneg (sub_nonneg.mpr hS₂) (sub_nonneg.mpr hd)]
  have ht : Real.sqrt (X^2+(W-d)^2) ≤ Q + (X-M/2) := by
    apply le_of_sq_le_sq _ (by linarith only [hQ,hM,hx])
    rw [Real.sq_sqrt (by positivity)]
    linarith only [hb,mul_nonneg (sub_nonneg.mpr hQ) (sub_nonneg.mpr hx)]
  have hu : 40/41*X+9/41*d ≤ Real.sqrt (X^2+d^2) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by positivity)]
    linarith only [sq_nonneg (9*X-40*d)]
  apply le_trans _ hu
  have ht' := mul_le_mul_of_nonneg_left ht (show 0 ≤ r by linarith only [hr])
  unfold Q at ht'
  linarith only [hlin,ht',mul_nonneg (show 0 ≤ 40/41-r by linarith only [hr'])
    (sub_nonneg.mpr hx)]

variable {n : ℕ} [NeZero n] {p : Fin n → Plane} (F : Frame p)

theorem Frame.rectangle (hp : BoundaryOrder p) :
    (2*span (fun i => F.X (p i)))^2 + (2*span (fun i => F.Y (p i)))^2 ≤ (perimeter p)^2 := by
  rw [F.span_eq hp _ _ F.dx,F.span_eq hp _ _ F.dy,mul_pow,mul_pow,← mul_add]
  nth_rw 2 [← mul_one (perimeter p ^ 2)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  linarith only [F.axes.width.1,F.axes.width.2]

theorem Frame.height_at (hp : BoundaryOrder p) {ε r : ℝ} (hε : ε^2=1) (z j : Fin n)
    (hz : ∀ i, ε*F.X (p i) ≤ ε*F.X (p z))
    (hr : 1/13 ≤ r) (hr' : r ≤ 1/2) (he : r + lam r*F.η ≤ intercept r) :
    perimeter p*r ≤ 40/41*(2*span (fun i => F.X (p i))) - 73/41*(2*span (fun i => F.Y (p i))) -
      2*(r+9/41)*(2*|F.Y (p z)-F.Y (p j)| - span (fun i => F.Y (p i))) := by
  obtain ⟨s,t,hs,ht,hst⟩ := F.tilt_at hp hε z j hz
  have hu (i : Fin n) (hi : F.w i ≠ 0) : (s*F.x i)^2 + (t*F.y i)^2 = 1 := by
    rw [mul_pow,mul_pow,hs,ht,one_mul,one_mul,F.unit i hi]
  have ha := Support.mean (F.axes.signs s t hs ht) hu hr hr' he
  simp only [abs_mul,sign_abs hs,sign_abs ht,one_mul] at ha
  rw [F.span_eq hp _ _ F.dx,F.span_eq hp _ _ F.dy]
  linarith only [mul_le_mul_of_nonneg_left ha F.pos.le,
    mul_le_mul_of_nonneg_left hst (show 0 ≤ 2*(r+9/41) by linarith only [hr])]

theorem Frame.radial (hp : BoundaryOrder p) {ε r : ℝ} (hε : ε^2=1) (z : Fin n)
    (hz : ∀ i, ε*F.X (p i) ≤ ε*F.X (p z))
    (hr : 1/13 ≤ r) (hr' : r ≤ 1/2) (he : r + lam r*F.η ≤ intercept r)
    (X : ℝ) (hx : span (fun i => F.X (p i))/2 ≤ X) :
    let y := fun i => F.Y (p i)
    let W := span y
    let d := min (y z - value y 0) (value y 0+W-y z)
    W + r*Real.sqrt (X^2+(W-d)^2) ≤ Real.sqrt (X^2+d^2) := by
  intro y W d
  have hlow := (value_bounds y z).1
  have hhigh := (value_bounds y z).2
  have hw : W = value y (n-1)-value y 0 := rfl
  have hd : d ≤ W/2 := by
    dsimp only [d]
    linarith only [min_le_left (y z - value y 0) (value y 0+W-y z),
      min_le_right (y z - value y 0) (value y 0+W-y z)]
  obtain ⟨j,hj⟩ : ∃ j : Fin n, |y z - y j| = W - d := by
    unfold d
    rcases le_total (y z - value y 0) (value y 0+W-y z) with h|h
    · refine ⟨Tuple.sort y ((n-1:ℕ):Fin n),?_⟩
      change |y z - value y (n-1)| = _
      rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr hhigh)]
      linarith only [hw]
    · refine ⟨Tuple.sort y 0,?_⟩
      change |y z - value y 0| = _
      rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr hlow)]
      ring
  apply radial_algebra (perimeter p) _ _ _ _ _ F.pos.le (span_nonneg _)
    (F.rectangle hp) hx hd hr hr'
  have hb := F.height_at hp hε z j hz hr hr' he
  change |F.Y (p z)-F.Y (p j)| = W-d at hj
  rw [hj] at hb
  change perimeter p*r ≤ _ - 2*(r+9/41)*(2*(W-d)-W) at hb
  rw [show 2*(W-d)-W = W-2*d by ring] at hb
  exact hb

#print axioms radial_algebra
#print axioms Frame.radial
end OddCycle
