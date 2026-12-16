import SiteGeometry

/-!
# Three-distance estimates in a strip

The sites may lie anywhere on the closed left side. The comparison point
may lie anywhere on the closed right side.
-/
open Set
open scoped RealInnerProductSpace
noncomputable section
namespace Balanced
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem Sites.slope_of_cosine (a v : E) (B C R : ℝ) (ha : a ≠ 0) (hv : v ≠ 0)
    (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hcoeff : (1+B^2-C^2)*(4*R^2+1) ≤ 2*B*(4*R^2-1))
    (hcos : (4*R^2-1)*(‖a‖*‖v‖) ≤ (4*R^2+1)*⟪a,v⟫) :
    ‖unitVec a - B • unitVec v‖ ≤ C := by
  have hd : ‖a‖*‖v‖*⟪unitVec a,unitVec v⟫ = ⟪a,v⟫ := by
    calc
      _ = ⟪‖a‖ • unitVec a, ‖v‖ • unitVec v⟫ := by
        rw [real_inner_smul_left,real_inner_smul_right,mul_assoc]
      _ = _ := by rw [recover_unitVec ha,recover_unitVec hv]
  apply le_of_sq_le_sq _ hC
  rw [norm_sub_sq_real,norm_unitVec ha,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg hB,norm_unitVec hv,real_inner_smul_right]
  have hpos := mul_pos (norm_pos_iff.mpr ha) (norm_pos_iff.mpr hv)
  apply le_of_mul_le_mul_left _ (show 0 < (4*R^2+1)*(‖a‖*‖v‖) from mul_pos (by positivity) hpos)
  have hh := congrArg (fun x : ℝ => 2*B*(4*R^2+1)*x) hd
  dsimp only at hh
  linarith only [hh,mul_le_mul_of_nonneg_right hcoeff hpos.le,
    mul_le_mul_of_nonneg_left hcos (show 0 ≤ 2*B by positivity)]

/-- The clipped comparison needs just the endpoint bound on the vertical cut. -/
theorem Sites.Band.compare (S : Sites.Band E) (z a v p : E) (R B C : ℝ)
    (hR : 1/2 ≤ R) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hx : S.c < S.X z) (hdep : R*S.W ≤ S.X z-S.c)
    (hcoef : (1+B^2-C^2)*(4*R^2+1) ≤ 2*B*(4*R^2-1))
    (hax : S.X a ≤ S.c) (hvx : S.X v ≤ S.c) (hpx : S.c ≤ S.X p)
    (hz : S.inside z) (ha : S.inside a) (hv : S.inside v) (hp : S.inside p)
    (hendpoint : ∀ u w, S.X u = S.c → S.X w = S.c → S.inside u → S.inside w →
      (B-C)*dist z w ≤ dist z u-dist u w) :
    0 ≤ C*dist p z + (dist z a-dist p a) - B*(dist z v-dist p v) := by
  obtain ⟨u,hux,hu,huL⟩ := S.clip a z ha hz hax hx.le
  obtain ⟨w,hwx,hw',hwL⟩ := S.clip v p hv hp hvx hpx
  have hu' : u ≠ z := fun h => hx.ne (hux.symm.trans (congrArg S.X h))
  have hw'' : w ≠ z := fun h => hx.ne (hwx.symm.trans (congrArg S.X h))
  have hcap := hendpoint u w hux hwx hu hw'
  have hcos := S.cosine z u w R hR hdep hu hw' hux hwx
  have hangle := Sites.slope_of_cosine _ _ B C R (sub_ne_zero.mpr hu') (sub_ne_zero.mpr hw'')
    hB hC hcoef hcos
  have hc := three_distance z u w p B C hu' hw'' hB hcap hangle
  rw [dist_comm a z,dist_comm u z] at huL
  rw [dist_comm v p,dist_comm w p] at hwL
  have ht := congrArg (fun x : ℝ => B*x) hwL
  dsimp only at ht
  linarith only [hc,huL,ht,dist_triangle_right p a u,
    mul_le_mul_of_nonneg_left (dist_triangle_right z v w) hB]

/-- The three-distance inequality at the peak, before summation. -/
theorem three_strip (z a v p : E) (X Y : E →ₗ[ℝ] ℝ) (c d W R B C : ℝ)
    (coords : ∀ q, ‖q‖^2 = (X q)^2+(Y q)^2) (hw : 0 ≤ W) (hR : 1 ≤ R)
    (hC : 0 ≤ C) (hBC : C ≤ B) (hx : c < X z) (hdep : R*W ≤ X z-c)
    (hcoef : (1+B^2-C^2)*(4*R^2+1) ≤ 2*B*(4*R^2-1))
    (hdepth : W+(B-C)*Real.sqrt ((X z-c)^2+(W-min (Y z-d) (d+W-Y z))^2) ≤
      Real.sqrt ((X z-c)^2+(min (Y z-d) (d+W-Y z))^2))
    (hax : X a ≤ c) (hvx : X v ≤ c) (hpx : c ≤ X p)
    (hz : Y z ∈ Icc d (d+W)) (ha : Y a ∈ Icc d (d+W))
    (hv : Y v ∈ Icc d (d+W)) (hp : Y p ∈ Icc d (d+W)) :
    0 ≤ C*dist p z + (dist z a-dist p a) - B*(dist z v-dist p v) := by
  let S : Sites.Band E := ⟨X,Y,c,d,W,coords,hw⟩
  apply S.compare z a v p R B C (by linarith only [hR]) (hC.trans hBC) hC hx hdep hcoef
    hax hvx hpx hz ha hv hp
  intro u w hux hwx hu hw'
  exact S.endpoint z u w B C hBC hz hu hw' hux hwx hdepth

#print axioms Sites.Band.compare
#print axioms Sites.slope_of_cosine
#print axioms three_strip
end Balanced
