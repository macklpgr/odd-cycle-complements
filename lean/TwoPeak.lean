import ThreeStrip
import PeakData
import Strip

/-!
# One far edge and a depth of 19/25

In the pentagon case the endpoint test is controlled by a pair of explicit
supporting linear functions. This argument works in either orientation.
-/
open Set Finset
noncomputable section
namespace Balanced
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem Sites.plane_support (x y L a b K : ℝ) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hl : L^2 = x^2+y^2) (hk : a^2+b^2 ≤ K^2) :
    a*x+b*|y| ≤ K*L := by
  apply le_of_sq_le_sq _ (mul_nonneg hK hL)
  rw [mul_pow,hl,← sq_abs y]
  linarith only [sq_nonneg (a*|y|-b*x),
    mul_le_mul_of_nonneg_right hk (show 0 ≤ x^2+|y|^2 by positivity)]

theorem Sites.Band.pentagon_endpoint (S : Sites.Band E) (z u w : E)
    (hdep : (19/25)*S.W ≤ S.X z-S.c)
    (hux : S.X u = S.c) (hwx : S.X w = S.c) (hu : S.inside u) (hw : S.inside w) :
    (1-6/5)*dist z w ≤ dist z u-dist u w := by
  have h₁ := S.distance z u
  have h₂ := S.distance z w
  rw [hux] at h₁
  rw [hwx] at h₂
  have h₃ := plane_support _ _ _ (247/250) (3/20) 1 dist_nonneg (by norm_num) h₁ (by norm_num)
  have h₄ := plane_support _ _ _ (33/250) (3/20) (1/5) dist_nonneg (by norm_num) h₂ (by norm_num)
  have h₅ := abs_sub_le (S.Y u) (S.Y z) (S.Y w)
  rw [abs_sub_comm (S.Y u) (S.Y z)] at h₅
  rw [S.same_line u w hux hwx]
  linarith only [h₃,h₄,h₅,hdep,interval_gap _ _ _ _ hu hw,S.width]

theorem Sites.Band.pentagon_edge (S : Sites.Band E) (z a v p : E)
    (hx : S.c < S.X z) (hdep : (19/25)*S.W ≤ S.X z-S.c)
    (hax : S.X a ≤ S.c) (hvx : S.X v ≤ S.c) (hpx : S.c ≤ S.X p)
    (hz : S.inside z) (ha : S.inside a) (hv : S.inside v) (hp : S.inside p) :
    0 ≤ edgeGain p z a v 1 1 (beta 2) := by
  have h := S.compare z a v p (19/25) 1 (6/5) (by norm_num) (by norm_num)
    (by norm_num) hx hdep (by norm_num) hax hvx hpx hz ha hv hp
    (fun u w => S.pentagon_endpoint z u w hdep)
  dsimp only [edgeGain]
  rw [show beta 2 = 1/2 by norm_num [beta]]
  rcases le_total (dist z a-dist p a) (dist z v-dist p v) with h₀|h₀
  · rw [abs_of_nonpos (sub_nonpos.mpr h₀)]
    linarith only [h]
  · rw [abs_of_nonneg (sub_nonneg.mpr h₀)]
    linarith only [h₀,dist_nonneg (x := p) (y := z)]

/-- Any single far edge with one endpoint of sufficient depth. -/
theorem two_peak (j : ℕ) (f : ℕ → E) (u v : E) (X Y : E →ₗ[ℝ] ℝ) (c d W : ℝ)
    (data : PeakData 2 j f u v X Y c d W (19/25)) (hzc : c < X (f j)) :
    0 ≤ lowerSum 2 f u v := by
  let S : Sites.Band E := ⟨X,Y,c,d,W,data.coords,data.width⟩
  unfold lowerSum
  rw [show 2-1 = (1:ℕ) by decide,sum_range_one]
  norm_num only [Nat.cast_zero,zero_add,Nat.cast_ofNat,show (2:ℝ)-1=1 by norm_num]
  have hj := data.peak
  rcases show j=0 ∨ j=1 by omega with rfl|rfl
  · rw [← edgeGain_reverse]
    exact S.pentagon_edge (f 0) v u (f 1) hzc data.deep data.capV data.capU
      (data.farX 1 (by decide)) (data.farY 0 (by decide)) data.vertV data.vertU
      (data.farY 1 (by decide))
  · exact S.pentagon_edge (f 1) u v (f 0) hzc data.deep data.capU data.capV
      (data.farX 0 (by decide)) (data.farY 1 (by decide)) data.vertU data.vertV
      (data.farY 0 (by decide))

#print axioms Sites.Band.pentagon_endpoint
#print axioms two_peak
end Balanced
