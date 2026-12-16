import StripPlane
import FarEdge

/-!
# A uniform signed lower bound for each edge

We reserve r times the first triangle-inequality slack. When the distance
difference increases, both remaining slacks pay for the change of sign.
This removes the need for a Monge inequality on far vertices.
-/
open Set
noncomputable section
namespace Balanced

def weight (m i : ℕ) : ℝ := ((i:ℝ)+1) * ((m:ℝ)-(i+1))

def gain {X : Type*} [PseudoMetricSpace X] (m i : ℕ) (u v p q : X) : ℝ :=
  edgeGain p q u v ((i:ℝ)+1) ((m:ℝ)-(i+1)) (beta m)

def rate {X : Type*} [PseudoMetricSpace X] (m i : ℕ) (u v p q : X) : ℝ :=
  gain m i u v p q / weight m i

/-- A signed linear lower bound that telescopes along paths, with length
replaced by chord on concatenation. -/
def pay {X : Type*} [PseudoMetricSpace X] (m : ℕ) (r : ℝ) (u v p q : X) : ℝ :=
  (1+r)*dist p q + (1+beta m+r)*(dist q u-dist p u) -
    (1+beta m)*(dist q v-dist p v)

theorem weight_pos {m i : ℕ} (hi : i+1 < m) : 0 < weight m i := by
  have h : (i:ℝ)+1 < m := by exact_mod_cast hi
  exact mul_pos (by positivity) (sub_pos.mpr h)

theorem weight_step {m i : ℕ} (hi : 2*(i+1) < m) : weight m i ≤ weight m (i+1) := by
  have h : 2*((i:ℝ)+1)+1 ≤ m := by exact_mod_cast (show 2*(i+1)+1 ≤ m from hi)
  unfold weight
  rw [Nat.cast_succ]
  linarith only [h]

theorem StripBounds.allowance {m : ℕ} {K r ρ : ℝ} (h : StripBounds m K r ρ) (hm : 2 ≤ m) :
    2*beta m + r ≤ 2 := by
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hpos : 0 < (m:ℝ) := by linarith only [hm']
  have hr : r ≤ 1 := by
    linarith only [h.r1,mul_le_mul_of_nonneg_left hm' h.r0]
  have hb : beta m * (m:ℝ) = (m:ℝ)-1 := div_mul_cancel₀ _ hpos.ne'
  apply le_of_mul_le_mul_right _ hpos
  linarith only [hr,h.r1,hb]

theorem gain_arithmetic (a b r β L U V : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr : r*b ≤ a) (hc : 2*β+r ≤ 2) (hu : |U| ≤ L) (hv : |V| ≤ L) :
    a*b*((1+r)*L + (1+β+r)*U - (1+β)*V) ≤
      ((a+b)^2-a*b)*L + (a+b)*(a*U-b*V) - β*a*b*|U-V| := by
  obtain ⟨hu₁,hu₂⟩ := abs_le.mp hu
  obtain ⟨hv₁,hv₂⟩ := abs_le.mp hv
  have hA := mul_nonneg ha (sub_nonneg.mpr hr)
  have hB := sq_nonneg b
  rcases le_total U V with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [mul_nonneg hA (show 0 ≤ L+U by linarith only [hu₁]),
      mul_nonneg hB (sub_nonneg.mpr hv₂)]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    have h₁ := mul_le_mul_of_nonneg_left (show U-V ≤ L+U by linarith only [hv₁]) hA
    have h₂ := mul_le_mul_of_nonneg_left (show U-V ≤ L-V by linarith only [hu₂]) hB
    have h₃ := mul_nonneg (mul_nonneg (mul_nonneg ha hb) (sub_nonneg.mpr hc)) (sub_nonneg.mpr h)
    have h₄ := mul_nonneg (sq_nonneg (a-b)) (sub_nonneg.mpr h)
    linarith only [h₁,h₂,h₃,h₄]

section Metric
variable {X : Type*} [PseudoMetricSpace X]

theorem pay_le_rate {m i : ℕ} {K r ρ : ℝ} (h : StripBounds m K r ρ)
    (hi : i+1 < m) (u v p q : X) :
    pay m r u v p q ≤ rate m i u v p q := by
  have hmi : (i:ℝ)+1 < m := by exact_mod_cast hi
  have hr : r*((m:ℝ)-(i+1)) ≤ (i:ℝ)+1 := by
    linarith only [h.r1,mul_nonneg h.r0 (Nat.cast_nonneg i), (Nat.cast_nonneg i : (0:ℝ) ≤ i)]
  have hu := abs_dist_sub_le q p u
  have hv := abs_dist_sub_le q p v
  rw [dist_comm q p] at hu hv
  unfold rate
  rw [le_div_iff₀ (weight_pos hi), mul_comm]
  exact gain_arithmetic _ _ _ _ _ _ _ (by positivity) (sub_pos.mpr hmi).le hr
    (h.allowance (by omega)) hu hv

theorem pay_compose (m : ℕ) (r : ℝ) (hr : 0 ≤ r) (u v p q z : X) :
    pay m r u v p z ≤ pay m r u v p q + pay m r u v q z := by
  unfold pay
  linarith only [mul_le_mul_of_nonneg_left (dist_triangle p q z)
    (show 0 ≤ 1+r by positivity)]

theorem rate_cut {m i : ℕ} (hi : i+1 < m) (u v p q w : X)
    (hs : dist p w + dist w q = dist p q) :
    rate m i u v p w + rate m i u v w q ≤ rate m i u v p q := by
  have hpen := mul_nonneg (beta_nonneg m (by omega)) (weight_pos hi).le
  let U := fun x => dist x u
  let V := fun x => dist x v
  have he : (U q-U p)-(V q-V p) =
      ((U w-U p)-(V w-V p)) + ((U q-U w)-(V q-V w)) := by ring
  have ha : |(U q-U p)-(V q-V p)| ≤ |(U w-U p)-(V w-V p)| + |(U q-U w)-(V q-V w)| :=
    he ▸ abs_add_le _ _
  unfold rate
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (weight_pos hi).le
  dsimp only [gain,edgeGain]
  rw [← hs]
  dsimp only [U,V] at ha
  unfold weight at hpen
  linarith only [mul_le_mul_of_nonneg_left ha hpen]

end Metric

section Inner
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem onEdge_dist_add (p q : E) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    dist p (onEdge p q t) + dist (onEdge p q t) q = dist p q := by
  have h₁ : p-onEdge p q t = t • (p-q) := by unfold onEdge; module
  have h₂ : onEdge p q t-q = (1-t) • (p-q) := by unfold onEdge; module
  simp only [dist_eq_norm,h₁,h₂,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg ht.1,abs_of_nonneg (sub_nonneg.mpr ht.2)]
  ring

theorem rate_of_sixty {m i : ℕ} (hi : i+1 < m) (u v p q : E) (h : seesSixty p q u v) :
    0 ≤ rate m i u v p q := by
  have hb : (0:ℝ) ≤ (m:ℝ)-(i+1) := sub_nonneg.mpr (by exact_mod_cast hi.le)
  exact div_nonneg
    (edgeGain_nonneg p q u v _ _ _ (by positivity) hb (beta_le_one m (by omega)) h)
    (weight_pos hi).le

theorem Strip.low_pay {m : ℕ} {u v z : E} (S : Strip m u v z) (hm : 0 < m)
    (p : E) (hp : S.contains p) (hl : S.low p) : 0 ≤ pay m S.r u v p z := by
  have h := S.low_changes p hp hl
  have h₁ := beta_nonneg m hm
  have h₂ := S.bounds.r0
  have hd := dist_nonneg (x := p) (y := z)
  unfold pay
  rcases le_total (dist z v-dist p v) 0 with hv|hv
  · exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos (by positivity) hv).trans
      (add_nonneg (mul_nonneg (by positivity) hd) (mul_nonneg (by positivity) h.1)))
  · have h₃ : dist z v-dist p v ≤ dist p z := by linarith only [dist_triangle_left z v p]
    linarith only [mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 1+S.r by positivity),
      mul_le_mul_of_nonneg_left h.2 (show 0 ≤ 1+beta m+S.r by positivity),
      mul_le_mul_of_nonneg_right S.bounds.ratio hv]

#print axioms gain_arithmetic
#print axioms pay_le_rate
#print axioms rate_cut
#print axioms Strip.low_pay
end Inner
end Balanced
