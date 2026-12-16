import ArcProfile

/-! # Attainment of every branch on three planar sites, allowing coincidences -/
noncomputable section
namespace OddCycle.Stability
open OddCycle.Tomar OddCycle.Tomar.Rigid CapsetPaper.Geom
open scoped Fin.NatCast

variable {m : ℕ} {a b c t u : ℝ}

theorem plateau_model (hm : 2 ≤ m) : Model m 1 0 1 := by
  have d := (Triangle.lengths 1 1 (by norm_num) (by norm_num)).1
  refine model_of_points hm Triangle.A (Triangle.B 1) Triangle.A d (dist_self _)
    ((dist_comm _ _).trans d) ?_ ?_
  · intro X Y Z h
    have eq : Z=1-X-Y := by linarith only [h]
    rw [eq]
    unfold quad
    nlinarith only [sq_nonneg (1-2*Y)]
  · refine ⟨1/2,1/2,0,by norm_num,by norm_num,le_rfl,by norm_num,?_⟩
    norm_num [quad]

theorem symmetric_model (hm : 2 ≤ m) (hu : 0 < u) (hl : u ≤ 1) :
    Model m (1-u^2) ((1+u)/2) ((1+u)/2) := by
  have ha : 0 ≤ 1-u^2 := by nlinarith only [hu,hl]
  obtain ⟨A,B,Z,d₁,d₂,d₃⟩ : ∃ A B Z : Plane, dist A B = 1-u^2 ∧
      dist A Z = (1+u)/2 ∧ dist B Z = (1+u)/2 := by
    rcases hl.eq_or_lt with he|hp
    · subst u
      have d := (Triangle.lengths 1 1 (by norm_num) (by norm_num)).1
      refine ⟨Triangle.A,Triangle.A,Triangle.B 1,?_⟩
      norm_num [d]
    · have h : 0 < 1-u^2 := by nlinarith only [hp,hu]
      exact ⟨_,_,_,Triangle.lengths (1-u^2) ((1+u)/2) h
        (by nlinarith only [hu,sq_nonneg u])⟩
  apply model_of_points hm A B Z d₁ d₂ d₃
  · intro X Y Z h
    have eq : Z=1-X-Y := by linarith only [h]
    rw [eq]
    unfold quad
    linarith only [mul_nonneg ha (sq_nonneg (X-Y)),sq_nonneg (1-(1+u)*(X+Y))]
  · refine ⟨1/(2*(1+u)),1/(2*(1+u)),u/(1+u),by positivity,by positivity,
      by positivity,?_,?_⟩
    · field_simp
      ring
    · unfold quad
      field_simp
      ring


theorem profile_data (hm : 2 ≤ m) (ht : 0 ≤ t) :
    ∃ a b c, Model m a b c ∧ Lm m - t ≤ value m a b c ∧ envelope m t ≤ err m a b c := by
  unfold envelope
  split
  · rename_i h
    obtain ⟨r,hr,he,rfl⟩ := small_param hm ht h
    have hn := ν_pos m
    have hu := hn.trans_le (ν_le_μ m)
    have hw : Weights (μ m) (μ m+r) (ν m) :=
      ⟨hu,by positivity,hn,by linarith only [ν_le_μ m,hu,hr],
        by linarith only [he],by linarith only [hn,hr]⟩
    refine ⟨_,_,_,hw.planar hm,?_,?_⟩
    · unfold value
      rw [graph_formula,trial _ _ _ hw (μν_sum m)]
      linarith only
    · unfold err
      apply le_max_of_le_right
      apply le_max_of_le_left
      rw [short_value hm hr]
      exact le_trans (by linarith only) (neg_le_abs _)
  · rename_i h
    rcases le_total (radius m t ^ 2 - base m ^ 2) (short m 1) with hS|hL
    · rw [max_eq_left hS]
      refine ⟨1,0,1,plateau_model hm,?_,?_⟩
      · have id : Lm m - value m 1 0 1 = changeover m := by
          rw [changeover_eq]
          unfold Lm value
          field_simp
          ring
        linarith only [id,le_of_not_gt h]
      · unfold err
        apply le_max_of_le_right
        apply le_max_of_le_left
        rw [zero_sub, abs_neg]
        exact le_abs_self _
    · rw [max_eq_right hL]
      obtain ⟨hr,hr1,hr2⟩ := interval hm ht
      refine ⟨_,_,_,symmetric_model hm ((base_bounds m).1.trans_le hr) hr1,?_,?_⟩
      · linarith only [value_identity m (radius m t),hr2]
      · unfold err
        apply le_max_of_le_left
        rw [long_eq]
        exact le_trans (by linarith only) (neg_le_abs _)

/-- A Euclidean list realizing the upper bound, at every nonnegative budget. -/
theorem profile_attained (hm : 2 ≤ m) (ht : 0 ≤ t) :
    IsCAT0 Plane ∧ ∃ x : Fin (2*m+1) → Plane, Arcs m x 0 ∧ Cq (distances x) = 1 ∧
      Lm m - t ≤ edgeSum (cycleCompl (2*m+1)) (distances x) ∧
      aligned m x 0 = envelope m t := by
  obtain ⟨a,b,c,⟨x,hx,hc,h1,h2,h3⟩,he,hd⟩ := profile_data hm ht
  have hs : Lm m - t ≤ edgeSum (cycleCompl (2*m+1)) (distances x) := by
    rw [block_value hm _ _ hx,h1,h2,h3]
    exact he
  refine ⟨(Balanced.Single.inner_comparison Plane).cat0,x,hx,hc,hs,
    le_antisymm (profile_upper hm ht x 0 hx hc hs) ?_⟩
  unfold aligned
  rwa [h1,h2,h3]

#print axioms profile_attained
end OddCycle.Stability
