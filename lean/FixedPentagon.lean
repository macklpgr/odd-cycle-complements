import FixedScalar
import TwoPeak

/-!
# The exact depth of a single far edge

The two supports are tangent simultaneously at the extremizing peak.
-/
open Finset
noncomputable section
namespace Balanced.Fixed

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem endpoint (S : Sites.Band E) (z u v : E)
    (hdep : two*S.W ≤ S.X z-S.c)
    (hux : S.X u = S.c) (hvx : S.X v = S.c) (hu : S.inside u) (hv : S.inside v) :
    (1-6/5)*dist z v ≤ dist z u-dist u v := by
  have h₁ := S.distance z u
  have h₂ := S.distance z v
  rw [hux] at h₁
  rw [hvx] at h₂
  have h₃ := Sites.plane_support _ _ _ s r 1 dist_nonneg (by norm_num) h₁
    (by linarith only [s_sq])
  have h₄ := Sites.plane_support _ _ _ q r (1/5) dist_nonneg (by norm_num) h₂
    (by linarith only [q_sq])
  have h₅ := abs_sub_le (S.Y u) (S.Y z) (S.Y v)
  rw [abs_sub_comm (S.Y u) (S.Y z)] at h₅
  have h₆ : (1-r)*S.W ≤ (s+q)*(S.X z-S.c) := by
    rw [← contact,mul_assoc]
    have hs := s_pos
    have hr := r_pos
    exact mul_le_mul_of_nonneg_left hdep (by unfold q; positivity)
  have h₇ := mul_le_mul_of_nonneg_left (interval_gap _ _ _ _ hu hv)
    (show 0 ≤ 1-r by linarith only [r_range.2])
  rw [S.same_line u v hux hvx]
  linarith only [h₃,h₄,h₆,h₇,mul_le_mul_of_nonneg_left h₅ r_pos.le]

theorem pentagon_gain (S : Sites.Band E) (z a v p : E)
    (hx : S.c < S.X z) (hdep : two*S.W ≤ S.X z-S.c)
    (hax : S.X a ≤ S.c) (hvx : S.X v ≤ S.c) (hpx : S.c ≤ S.X p)
    (hz : S.inside z) (ha : S.inside a) (hv : S.inside v) (hp : S.inside p) :
    0 ≤ edgeGain p z a v 1 1 (beta 2) := by
  have h₁ : (2/3)*S.W ≤ S.X z-S.c :=
    (mul_le_mul_of_nonneg_right (by linarith only [two_lower] : 2/3 ≤ two) S.width).trans hdep
  have h := S.compare z a v p (2/3) 1 (6/5) (by norm_num) (by norm_num)
    (by norm_num) hx h₁ (by norm_num) hax hvx hpx hz ha hv hp
    (fun u w => endpoint S z u w hdep)
  dsimp only [edgeGain]
  rw [show beta 2 = 1/2 by norm_num [beta]]
  rcases le_total (dist z a-dist p a) (dist z v-dist p v) with h₀|h₀
  · rw [abs_of_nonpos (sub_nonpos.mpr h₀)]
    linarith only [h]
  · rw [abs_of_nonneg (sub_nonneg.mpr h₀)]
    linarith only [h₀,dist_nonneg (x := p) (y := z)]

theorem pentagon {j : ℕ} {f : ℕ → E} {u v : E} {X Y : E →ₗ[ℝ] ℝ} {c d W : ℝ}
    (data : PeakData 2 j f u v X Y c d W two) (hzc : c < X (f j)) :
    0 ≤ lowerSum 2 f u v := by
  let S : Sites.Band E := ⟨X,Y,c,d,W,data.coords,data.width⟩
  unfold lowerSum
  rw [show 2-1 = (1:ℕ) by decide,sum_range_one]
  norm_num only [Nat.cast_zero,zero_add,Nat.cast_ofNat,show (2:ℝ)-1=1 by norm_num]
  have hj := data.peak
  rcases show j=0 ∨ j=1 by omega with rfl|rfl
  · rw [← edgeGain_reverse]
    exact pentagon_gain S (f 0) v u (f 1) hzc data.deep data.capV data.capU
      (data.farX 1 (by decide)) (data.farY 0 (by decide)) data.vertV data.vertU
      (data.farY 1 (by decide))
  · exact pentagon_gain S (f 1) u v (f 0) hzc data.deep data.capU data.capV
      (data.farX 0 (by decide)) (data.farY 1 (by decide)) data.vertU data.vertV
      (data.farY 0 (by decide))

#print axioms endpoint
#print axioms pentagon
end Balanced.Fixed
