import StripScalar

/-!
# Geometry of near and far starts in a strip

The near test bounds both endpoint increments directly. For a deep point,
the angular test follows from a bound on the determinant of the radial vectors.
-/
open scoped RealInnerProductSpace
open Set
noncomputable section
namespace Balanced

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Geometry shared by either oriented half of a split. -/
structure Strip (m : ℕ) (u v z : E) where
  X : E →ₗ[ℝ] ℝ
  Y : E →ₗ[ℝ] ℝ
  c : ℝ
  d : ℝ
  W : ℝ
  K : ℝ
  r : ℝ
  ρ : ℝ
  coords : ∀ p : E, ‖p‖^2 = (X p)^2 + (Y p)^2
  bounds : StripBounds m K r ρ
  width : 0 ≤ W
  capU : X u ≤ c
  capV : X v ≤ c
  vertU : Y u ∈ Icc d (d+W)
  vertV : Y v ∈ Icc d (d+W)
  vertZ : Y z ∈ Icc d (d+W)
  deep : K*W ≤ X z - c

theorem interval_gap (x y d W : ℝ) (hx : x ∈ Icc d (d+W)) (hy : y ∈ Icc d (d+W)) :
    |x-y| ≤ W := by
  rw [abs_le]
  constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]

theorem map_onEdge (X : E →ₗ[ℝ] ℝ) (p q : E) (t : ℝ) :
    X (onEdge p q t) = (1-t)*X p + t*X q := by
  rw [onEdge,map_add,map_smul,map_sub,smul_eq_mul]
  ring

namespace Strip
variable {m : ℕ} {u v z : E} (S : Strip m u v z)

/-- A point in the part of the strip on the far side of the cut. -/
def contains (p : E) : Prop := S.c ≤ S.X p ∧ S.Y p ∈ Icc S.d (S.d+S.W)

/-- The low side includes equality at the depth threshold. -/
def low (p : E) : Prop := S.X p - S.c ≤ cutFactor*S.W

theorem contains_onEdge {p q : E} (hp : S.contains p) (hq : S.contains q)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : S.contains (onEdge p q t) := by
  have h := sub_nonneg.mpr ht.2
  unfold contains
  rw [map_onEdge, map_onEdge]
  refine ⟨?_, ?_, ?_⟩
  · linarith only [mul_le_mul_of_nonneg_left hp.1 h, mul_le_mul_of_nonneg_left hq.1 ht.1]
  · linarith only [mul_le_mul_of_nonneg_left hp.2.1 h, mul_le_mul_of_nonneg_left hq.2.1 ht.1]
  · linarith only [mul_le_mul_of_nonneg_left hp.2.2 h, mul_le_mul_of_nonneg_left hq.2.2 ht.1]

theorem dot (p q : E) : ⟪p,q⟫ = S.X p*S.X q + S.Y p*S.Y q := by
  have h := norm_add_sq_real p q
  rw [S.coords, S.coords, S.coords, map_add, map_add] at h
  linarith only [h]

theorem dist_sq (p q : E) :
    dist p q^2 = (S.X p-S.X q)^2 + (S.Y p-S.Y q)^2 := by
  rw [dist_eq_norm,S.coords,map_sub,map_sub]

theorem proj_le (p q : E) : S.X p - S.X q ≤ dist p q := by
  apply le_of_sq_le_sq _ dist_nonneg
  rw [S.dist_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem dist_upper (p q : E)
    (hp : S.Y p ∈ Icc S.d (S.d+S.W)) (hq : S.Y q ∈ Icc S.d (S.d+S.W)) :
    dist p q^2 ≤ (S.X p-S.X q)^2 + S.W^2 := by
  rw [S.dist_sq]
  have h := abs_le.mp (interval_gap _ _ _ _ hp hq)
  exact add_le_add_left (sq_le_sq' h.1 h.2) _

theorem low_changes (p : E) (hp : S.contains p) (hl : S.low p) :
    0 ≤ dist z u - dist p u ∧ S.ρ*(dist z v-dist p v) ≤ dist z u-dist p u := by
  obtain ⟨A,B,hA,hA',hB,hB',hD,hρ⟩ :=
    S.bounds.low_linear S.W (S.X p-S.c) (S.X z-S.c) S.width
      (sub_nonneg.mpr hp.1) hl S.deep
  have hu : dist p u ≤ (S.c-S.X u) + A := by
    apply shifted_bound _ _ _ _ _ (sub_nonneg.mpr S.capU) hA' _ hA
    rw [show S.c-S.X u + (S.X p-S.c) = S.X p-S.X u by ring]
    exact S.dist_upper p u hp.2 S.vertU
  have hv : dist z v ≤ (S.c-S.X v+(S.X z-S.c-S.K*S.W)) + B := by
    apply shifted_bound _ _ _ _ _ (add_nonneg (sub_nonneg.mpr S.capV) (sub_nonneg.mpr S.deep)) hB' _ hB
    rw [show S.c-S.X v+(S.X z-S.c-S.K*S.W)+S.K*S.W = S.X z-S.X v by ring]
    exact S.dist_upper z v S.vertZ S.vertV
  constructor
  · linarith only [S.proj_le z u, hu,hD]
  · linarith only [S.proj_le z u, hu,hρ, mul_le_mul_of_nonneg_left hv S.bounds.ρ0,
      mul_le_mul_of_nonneg_left (S.proj_le p v) S.bounds.ρ0]

theorem high_angle (p : E) (hp : S.Y p ∈ Icc S.d (S.d+S.W))
    (hx : cutFactor*S.W < S.X p-S.c) (hu : p ≠ u) (hv : p ≠ v) :
    InnerProductGeometry.angle (p-u) (p-v) ≤ Real.pi/3 := by
  have hxa : cutFactor*S.W < S.X (p-u) := by rw [map_sub]; linarith only [hx,S.capU]
  have hxb : cutFactor*S.W < S.X (p-v) := by rw [map_sub]; linarith only [hx,S.capV]
  have hw := mul_nonneg cut_pos.le S.width
  have ha := hw.trans_lt hxa
  have hb := hw.trans_lt hxb
  have hs : |S.Y (p-u)| ≤ S.W := by rw [map_sub]; exact interval_gap _ _ _ _ hp S.vertU
  have ht : |S.Y (p-v)| ≤ S.W := by rw [map_sub]; exact interval_gap _ _ _ _ hp S.vertV
  have hu' : |S.Y (p-u)-S.Y (p-v)| ≤ S.W := by
    rw [map_sub,map_sub,show S.Y p-S.Y u-(S.Y p-S.Y v) = S.Y v-S.Y u by ring]
    exact interval_gap _ _ _ _ S.vertV S.vertU
  have hdet := det_bound _ _ _ _ _ ha hb hxa.le hxb.le hs ht hu'
  have hdot := dot_bound _ _ _ _ ha hb hdet
  have hπ : Real.pi/3 ∈ Icc (0:ℝ) Real.pi := by
    constructor <;> linarith only [Real.pi_pos]
  apply (Real.strictAntiOn_cos.le_iff_ge hπ
    ⟨InnerProductGeometry.angle_nonneg _ _,InnerProductGeometry.angle_le_pi _ _⟩).mp
  rw [Real.cos_pi_div_three,InnerProductGeometry.cos_angle,S.dot]
  apply (le_div_iff₀ (mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hu))
    (norm_pos_iff.mpr (sub_ne_zero.mpr hv)))).mpr
  apply le_of_sq_le_sq _ hdot.1
  rw [mul_pow,mul_pow,S.coords,S.coords]
  linarith only [hdot.2]

theorem high_edge (p q : E) (hp : S.contains p) (hq : S.contains q)
    (hx : ¬ S.low p) (hy : cutFactor*S.W ≤ S.X q-S.c) : seesSixty p q u v := by
  intro t ht hu hv
  apply S.high_angle _ (S.contains_onEdge hp hq t ⟨ht.1.le,ht.2.le⟩).2 _ hu hv
  rw [map_onEdge]
  have h0 : cutFactor*S.W < S.X p-S.c := lt_of_not_ge hx
  linarith only [mul_lt_mul_of_pos_left h0 (sub_pos.mpr ht.2), mul_le_mul_of_nonneg_left hy ht.1.le]

theorem crossing (p q : E) (hp : ¬ S.low p) (hq : S.low q) :
    ∃ t ∈ Icc (0:ℝ) 1, S.X (onEdge p q t)-S.c = cutFactor*S.W := by
  have hx : cutFactor*S.W < S.X p-S.c := lt_of_not_ge hp
  unfold low at hq
  have hd : 0 < S.X p-S.X q := by linarith only [hx,hq]
  let t := (S.X p-S.c-cutFactor*S.W)/(S.X p-S.X q)
  refine ⟨t, ⟨div_nonneg (sub_nonneg.mpr hx.le) hd.le, (div_le_one hd).2 ?_⟩, ?_⟩
  · linarith only [hq]
  · rw [map_onEdge]
    have he : t*(S.X p-S.X q) = S.X p-S.c-cutFactor*S.W := div_mul_cancel₀ _ hd.ne'
    linarith only [he]

#print axioms low_changes
#print axioms high_edge
#print axioms crossing
end Strip
end Balanced
