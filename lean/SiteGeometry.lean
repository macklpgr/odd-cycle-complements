import ThreeDistance
import StripGain

/-!
# Clipping the two sites to a common line

Height margins control the two extreme distances. The angular estimate uses
the arithmetic mean bound on a product of lengths.
-/
open Set
open scoped RealInnerProductSpace
noncomputable section
namespace Balanced.Sites

/-- Vertical distance to the closer of the two horizontal sides. -/
def margin (d W y : ℝ) : ℝ := min (y-d) (d+W-y)

theorem margin_nonneg {d W y : ℝ} (h : y ∈ Icc d (d+W)) : 0 ≤ margin d W y :=
  le_min (sub_nonneg.mpr h.1) (sub_nonneg.mpr h.2)

theorem margin_gap (d W x y : ℝ) (hy : y ∈ Icc d (d+W)) :
    |x-y| ≤ W - margin d W x := by
  apply abs_le'.mpr
  constructor
  · linarith only [hy.1,show margin d W x ≤ d+W-x from min_le_right _ _]
  · linarith only [hy.2,show margin d W x ≤ x-d from min_le_left _ _]

theorem margin_lipschitz (d W x y : ℝ) :
    margin d W x ≤ |x-y| + margin d W y := by
  unfold margin
  rcases le_total (y-d) (d+W-y) with h|h
  · rw [min_eq_left h]
    linarith only [min_le_left (x-d) (d+W-x),le_abs_self (x-y)]
  · rw [min_eq_right h]
    linarith only [min_le_right (x-d) (d+W-x),neg_le_abs (x-y)]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Coordinates for the strip. The whole plane need not be filled. -/
structure Band (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  X : E →ₗ[ℝ] ℝ
  Y : E →ₗ[ℝ] ℝ
  c : ℝ
  d : ℝ
  W : ℝ
  coords : ∀ p : E, ‖p‖^2 = (X p)^2 + (Y p)^2
  width : 0 ≤ W

namespace Band
variable (S : Band E)

def inside (p : E) : Prop := S.Y p ∈ Icc S.d (S.d+S.W)

def floor (p : E) : ℝ := margin S.d S.W (S.Y p)

theorem distance (p q : E) :
    dist p q ^ 2 = (S.X p-S.X q)^2 + (S.Y p-S.Y q)^2 := by
  rw [dist_eq_norm,S.coords,map_sub,map_sub]

theorem same_line (p q : E) (hp : S.X p = S.c) (hq : S.X q = S.c) :
    dist p q = |S.Y p-S.Y q| := by
  apply (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).mp
  rw [S.distance,hp,hq,sq_abs,sub_self]
  ring

/-- Inclusive crossing, allowing both endpoints already to lie on the cut. -/
theorem clip (p q : E) (hp : S.inside p) (hq : S.inside q)
    (hx : S.X p ≤ S.c) (hy : S.c ≤ S.X q) :
    ∃ w : E, S.X w = S.c ∧ S.inside w ∧ dist p w + dist w q = dist p q := by
  rcases hx.eq_or_lt with h|h
  · exact ⟨p,h,hp,by rw [dist_self,zero_add]⟩
  have hd := sub_pos.mpr (h.trans_le hy)
  let t := (S.c-S.X p)/(S.X q-S.X p)
  have ht : t ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr h.le) hd.le,
      (div_le_one hd).2 (sub_le_sub hy le_rfl)⟩
  refine ⟨onEdge p q t, ?_, ?_, onEdge_dist_add p q t ht⟩
  · rw [map_onEdge]
    have he : t*(S.X q-S.X p) = S.c-S.X p := div_mul_cancel₀ _ hd.ne'
    linarith only [he]
  · unfold inside
    rw [map_onEdge]
    have ht' := sub_nonneg.mpr ht.2
    constructor
    · linarith only [mul_le_mul_of_nonneg_left hp.1 ht',mul_le_mul_of_nonneg_left hq.1 ht.1]
    · linarith only [mul_le_mul_of_nonneg_left hp.2 ht',mul_le_mul_of_nonneg_left hq.2 ht.1]

theorem deep_lower (z a : E) (hz : S.inside z) (ha : S.inside a) (hax : S.X a = S.c) :
    Real.sqrt ((S.X z-S.c)^2+(S.floor z)^2) ≤ dist z a + S.floor a := by
  have hm : 0 ≤ S.floor a := margin_nonneg ha
  have hm' : 0 ≤ S.floor z := margin_nonneg hz
  have hl : S.floor z ≤ |S.Y z-S.Y a| + S.floor a := margin_lipschitz _ _ _ _
  have hs := (sq_le_sq₀ hm' (hm'.trans hl)).2 hl
  have he := S.distance z a
  rw [hax] at he
  have hd : |S.Y z-S.Y a| ≤ dist z a := by
    apply le_of_sq_le_sq _ dist_nonneg
    rw [sq_abs]
    linarith only [he,sq_nonneg (S.X z-S.c)]
  rw [Real.sqrt_le_iff]
  refine ⟨add_nonneg dist_nonneg hm, ?_⟩
  linarith only [he,hs,sq_abs (S.Y z-S.Y a),mul_le_mul_of_nonneg_right hd hm]

theorem deep_upper (z v : E) (hv : S.inside v) (hvx : S.X v = S.c) :
    dist z v ≤ Real.sqrt ((S.X z-S.c)^2+(S.W-S.floor z)^2) := by
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (by positivity),S.distance,hvx]
  have hg := abs_le.mp (margin_gap S.d S.W (S.Y z) (S.Y v) hv)
  exact add_le_add_left (sq_le_sq' hg.1 hg.2) _

theorem endpoint (z a v : E) (B C : ℝ) (hBC : C ≤ B)
    (hz : S.inside z) (ha : S.inside a) (hv : S.inside v)
    (hax : S.X a = S.c) (hvx : S.X v = S.c)
    (hdepth : S.W+(B-C)*Real.sqrt ((S.X z-S.c)^2+(S.W-S.floor z)^2) ≤
      Real.sqrt ((S.X z-S.c)^2+(S.floor z)^2)) :
    (B-C)*dist z v ≤ dist z a-dist a v := by
  have h₁ : |S.Y a-S.Y v| ≤ S.W-S.floor a := margin_gap _ _ _ _ hv
  rw [S.same_line a v hax hvx]
  linarith only [h₁,S.deep_lower z a hz ha hax,hdepth,
    mul_le_mul_of_nonneg_left (S.deep_upper z v hv hvx) (sub_nonneg.mpr hBC)]

theorem cosine (z a v : E) (R : ℝ) (hR : 1/2 ≤ R) (hdep : R*S.W ≤ S.X z-S.c)
    (ha : S.inside a) (hv : S.inside v) (hax : S.X a = S.c) (hvx : S.X v = S.c) :
    (4*R^2-1)*(‖a-z‖*‖v-z‖) ≤ (4*R^2+1)*⟪a-z,v-z⟫ := by
  have hu := S.distance a z
  have hw := S.distance v z
  rw [dist_eq_norm,hax] at hu
  rw [dist_eq_norm,hvx] at hw
  have hgap := S.same_line a v hax hvx
  rw [dist_eq_norm] at hgap
  have hd := norm_sub_sq_real (a-z) (v-z)
  rw [sub_sub_sub_cancel_right,hgap,sq_abs] at hd
  have hy := abs_le.mp (interval_gap _ _ _ _ ha hv)
  have hyy := sq_le_sq' hy.1 hy.2
  have hp : 2*(‖a-z‖*‖v-z‖) ≤ 2*⟪a-z,v-z⟫ + S.W^2 := by
    linarith only [hd,hyy,sq_nonneg (‖a-z‖-‖v-z‖)]
  have hx : 0 ≤ R*S.W := mul_nonneg (show 0 ≤ R by linarith only [hR]) S.width
  have hxx := (sq_le_sq₀ hx (hx.trans hdep)).2 hdep
  have hl : (4*R^2-1)*S.W^2 ≤ 4*⟪a-z,v-z⟫ := by
    linarith only [hxx,hyy,hd,hu,hw,sq_nonneg ((S.Y a-S.Y z)+(S.Y v-S.Y z))]
  have hpos : 0 ≤ 4*R^2-1 := by linarith only [hR,sq_nonneg (R-1/2)]
  linarith only [hl,mul_le_mul_of_nonneg_left hp hpos]

end Band
#print axioms Band.clip
#print axioms Band.endpoint
#print axioms Band.cosine
end Balanced.Sites
