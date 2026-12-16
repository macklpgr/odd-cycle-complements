import DeepPeak

/-! # Euclidean strip formulation and the three-width quantitative bound -/
open Set
noncomputable section
namespace Balanced.Deep

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem linear_axis (X : E →ₗ[ℝ] ℝ) (c : ℝ) (h : ∀ p, |X p| ≤ ‖p‖) :
    Axis (fun p => X p-c) := by
  constructor
  · intro p q
    dsimp only
    rw [sub_sub_sub_cancel_right,← map_sub,dist_eq_norm]
    exact h _
  · intro x y
    refine ⟨onEdge x y,(onEdge_continuous x y).continuousOn,by simp [onEdge],
      by simp [onEdge],?_⟩
    intro t ht
    have ht' := sub_nonneg.mpr ht.2
    refine ⟨?_,?_,?_,?_⟩
    · have he : x-onEdge x y t = t • (x-y) := by unfold onEdge; module
      rw [dist_eq_norm,dist_eq_norm,he,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    · have he : onEdge x y t-y = (1-t) • (x-y) := by unfold onEdge; module
      rw [dist_eq_norm,dist_eq_norm,he,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht']
    · rw [map_onEdge]
      exact le_of_eq (by ring)
    · intro p
      have he : p-onEdge x y t = (1-t) • (p-x)+t • (p-y) := by unfold onEdge; module
      have hd := norm_sub_sq_real (p-x) (p-y)
      rw [show (p-x)-(p-y)=y-x by abel,norm_sub_rev y x] at hd
      simp only [dist_eq_norm,he,norm_add_sq_real,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1,
        abs_of_nonneg ht',real_inner_smul_left,real_inner_smul_right]
      rw [hd]
      exact le_of_eq (by ring)

variable {m j : ℕ} {f : ℕ → E} {u v : E} {X Y : E →ₗ[ℝ] ℝ} {c d W K ρ : ℝ}

/-- The position of the deep vertex in the chain is arbitrary. The remaining
vertices may be repeated and may cross each other. -/
theorem strip_bound (S : PeakData m j f u v X Y c d W K) (hr : 1/2 ≤ ρ) (hr' : ρ ≤ 1)
    (hX : W+ρ*Real.sqrt (W^2+(X (f j)-c)^2) ≤ X (f j)-c) :
    (2*ρ-1)*partialLength m (m-1) f ≤ lowerSum m f u v := by
  let T := fun p => X p-c
  have ha : Axis T := by
    apply linear_axis
    intro p
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [sq_abs,S.coords]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have he (x y : E) (hx : Y x ∈ Icc d (d+W)) (hy : Y y ∈ Icc d (d+W)) :
      dist x y^2 ≤ (T x-T y)^2+W^2 := by
    unfold T
    rw [dist_eq_norm,S.coords,map_sub,map_sub,sub_sub_sub_cancel_right]
    have h := abs_le.mp (interval_gap _ _ _ _ hx hy)
    exact add_le_add le_rfl (sq_le_sq' h.1 h.2)
  have hf (i : ℕ) (hi : i < m) : Inside T W u v (f i) :=
    ⟨sub_nonneg.mpr (S.farX i hi),he _ _ (S.farY i hi) S.vertU,he _ _ (S.farY i hi) S.vertV⟩
  have ht : Tube T W ρ u v (f j) := ⟨ha,S.width,hr,hr',sub_nonpos.mpr S.capU,
    sub_nonpos.mpr S.capV,he _ _ S.vertU S.vertV,hf j S.peak,hX⟩
  exact quantitative_peak m j f u v S.peak ht hf

theorem quarter_peak (S : PeakData m j f u v X Y c d W 3) :
    (1/4)*partialLength m (m-1) f ≤ lowerSum m f u v := by
  have hx := S.deep
  let P := X (f j)-c
  have hp : 0 ≤ P-3*W := sub_nonneg.mpr hx
  have h : W+5/8*Real.sqrt (W^2+P^2) ≤ P := by
    rw [add_comm, ← le_sub_iff_add_le]
    apply le_of_sq_le_sq _ (show 0 ≤ P-W by linarith only [hp,S.width])
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    linarith only [sq_nonneg (P-3*W),mul_nonneg hp S.width,sq_nonneg W]
  have hb := strip_bound S (by norm_num : (1:ℝ)/2 ≤ 5/8) (by norm_num) h
  linarith only [hb]

#print axioms linear_axis
#print axioms strip_bound
#print axioms quarter_peak
end Balanced.Deep
