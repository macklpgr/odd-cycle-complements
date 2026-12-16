import SharpThreshold
import StripGain
import Balance

/-!
# From the open-edge angle bound to one comparison point

The squared angle test is continuous even at coincidences. If the sign
does not select an endpoint, the intermediate value theorem provides a
point with equal weighted radii.
-/
open Set Finset
open scoped RealInnerProductSpace
noncomputable section
namespace Balanced.Single
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Sees (x y u v : E) (θ : ℝ) : Prop :=
  ∀ t ∈ Ioo (0:ℝ) 1, onEdge x y t ≠ u → onEdge x y t ≠ v →
    InnerProductGeometry.angle (onEdge x y t-u) (onEdge x y t-v) ≤ θ

def AllEdges (m : ℕ) (f : ℕ → E) (u v : E) (θ : ℝ) : Prop :=
  ∀ i ∈ range (m-1), Sees (f i) (f (i+1)) u v θ

theorem ang_of_cos (z u v : E) (a b k c : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hcoef : a^2+b^2-k^2 ≤ 2*a*b*c)
    (hang : z ≠ u → z ≠ v → c ≤ Real.cos (InnerProductGeometry.angle (z-u) (z-v))) :
    ang z u v a b k := by
  by_cases hu : z=u
  · subst u
    simp [ang]
  by_cases hv : z=v
  · subst v
    simp [ang,dist_comm]
  have h := hang hu hv
  rw [InnerProductGeometry.cos_angle] at h
  have h₁ := mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hu))
    (norm_pos_iff.mpr (sub_ne_zero.mpr hv))
  have h₂ := (le_div_iff₀ h₁).mp h
  have h₃ := norm_sub_sq_real (z-u) (z-v)
  rw [show (z-u)-(z-v)=v-u by abel,norm_sub_rev v u] at h₃
  unfold ang
  simp only [dist_eq_norm]
  rw [h₃]
  linarith only [mul_le_mul_of_nonneg_right hcoef h₁.le,
    mul_le_mul_of_nonneg_left h₂ (mul_pos ha hb).le]

theorem Sees.closed {x y u v : E} {θ : ℝ} (h : Sees x y u v θ)
    (hθ : θ ≤ Real.pi) (a b k : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hcoef : a^2+b^2-k^2 ≤ 2*a*b*Real.cos θ) :
    ∀ t ∈ Icc (0:ℝ) 1, ang (onEdge x y t) u v a b k := by
  have hs : Ioo (0:ℝ) 1 ⊆ {t | ang (onEdge x y t) u v a b k} := by
    intro t ht
    apply ang_of_cos _ _ _ _ _ _ _ ha hb hcoef
    intro hu hv
    exact Real.cos_le_cos_of_nonneg_of_le_pi (InnerProductGeometry.angle_nonneg _ _) hθ
      (h t ht hu hv)
  have hc : IsClosed {t | ang (onEdge x y t) u v a b k} := by
    have hp := onEdge_continuous x y
    unfold ang
    apply isClosed_le <;> fun_prop
  have ht := closure_minimal hs hc
  rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)] at ht
  exact fun _ h₀ => ht h₀

theorem test_of_closed (x y u v : E) (a b k : ℝ)
    (h : ∀ t ∈ Icc (0:ℝ) 1, ang (onEdge x y t) u v a b k) :
    Test x y u v a b k := by
  by_cases hx : a*dist x u ≤ b*dist x v
  · refine ⟨x,by simp,Or.inl rfl,Or.inr hx,?_⟩
    simpa only [onEdge,zero_smul,add_zero] using h 0 (left_mem_Icc.mpr zero_le_one)
  by_cases hy : b*dist y v ≤ a*dist y u
  · refine ⟨y,by simp,Or.inr hy,Or.inl rfl,?_⟩
    simpa only [onEdge,one_smul,add_sub_cancel] using h 1 (right_mem_Icc.mpr zero_le_one)
  let D := fun t => a*dist (onEdge x y t) u-b*dist (onEdge x y t) v
  have hD : Continuous D := by
    have hp := onEdge_continuous x y
    unfold D
    fun_prop
  have h₀ : 0 ≤ D 0 := by simpa [D,onEdge] using sub_nonneg.mpr (le_of_not_ge hx)
  have h₁ : D 1 ≤ 0 := by simpa [D,onEdge] using sub_nonpos.mpr (le_of_not_ge hy)
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' zero_le_one hD.continuousOn
    (show (0:ℝ) ∈ Icc (D 1) (D 0) from ⟨h₁,h₀⟩)
  have hd := sub_eq_zero.mp he
  exact ⟨onEdge x y t,onEdge_dist_add _ _ t ht,Or.inr hd.ge,Or.inr hd.le,h t ht⟩

theorem angular_certificate (m : ℕ) (f : ℕ → E) (u v : E) (θ : ℝ)
    (hm : 2 ≤ m) (hπ : θ ≤ Real.pi) (hc : threshold m ≤ Real.cos θ)
    (hang : AllEdges m f u v θ) : Certificate m f u v := by
  intro i hi
  have hi' := mem_range.mp hi
  let a := (i:ℝ)+1
  let b := (m:ℝ)-a
  have ha : 1 ≤ a := by unfold a; linarith only [Nat.cast_nonneg i (α := ℝ)]
  have hb : 1 ≤ b := by
    have he : (i:ℝ)+2 ≤ m := by exact_mod_cast (show i+2 ≤ m by omega)
    unfold b a
    linarith only [he]
  have he := sufficient m hm a b (Real.cos θ) ha hb (by unfold b; ring) hc
  have hs := coefficients a b (beta m) (zero_lt_one.trans_le ha) (zero_lt_one.trans_le hb)
    (beta_nonneg m (by omega))
  exact test_of_closed _ _ _ _ _ _ _ ((hang i hi).closed hπ _ _ _ hs.1 hs.2.1 he)

theorem angular_energy (m : ℕ) (f : ℕ → E) (u v : E) (θ : ℝ)
    (hm : 2 ≤ m) (hπ : θ ≤ Real.pi) (hc : threshold m ≤ Real.cos θ)
    (hang : AllEdges m f u v θ) : 0 ≤ energy m f u v :=
  (angular_certificate m f u v θ hm hπ hc hang).energy_nonneg (inner_comparison E) hm

theorem angular_scores (m : ℕ) (f q : ℕ → E) (θ : ℝ)
    (hm : 2 ≤ m) (hπ : θ ≤ Real.pi) (hc : threshold m ≤ Real.cos θ)
    (hang : AllEdges m f (q 0) (q m) θ) :
    0 ≤ energy m f (q 0) (q m) ∧ 0 ≤ max (score m f q (q 0)) (score m f q (q m)) := by
  have ht := angular_energy _ _ _ _ _ hm hπ hc hang
  exact ⟨ht,ht.trans (energy_le_max m (by omega) f q)⟩

#print axioms angular_certificate
#print axioms angular_energy
#print axioms angular_scores
end Balanced.Single
