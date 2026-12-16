import Sites

/-! # Euclidean realization and capacity of the repeated triangle -/
noncomputable section
namespace OddCycle.Stability
open OddCycle.Tomar OddCycle.Tomar.Rigid CapsetPaper.Geom
open scoped Fin.NatCast

private theorem square_dist (x y : Plane) :
    dist x y ^ 2 = (x 0-y 0)^2+(x 1-y 1)^2 := by
  rw [dist_eq_norm,EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
  simp only [Real.norm_eq_abs,sq_abs,PiLp.sub_apply]

theorem realize {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : c < a+b) (hac : b < a+c) (hbc : a < b+c) :
    ∃ A B Z : Plane, dist A B = a ∧ dist A Z = b ∧ dist B Z = c := by
  let t := (a^2+b^2-c^2)/(2*a)
  have ht : 2*a*t = a^2+b^2-c^2 := by unfold t; field_simp
  have hz : 0 ≤ b^2-t^2 := by
    have herm : b^2-t^2 = (a+b+c)*(a+b-c)*(a+c-b)*(b+c-a)/(4*a^2) := by
      unfold t
      field_simp
      ring
    rw [herm]
    have h₁ := sub_pos.mpr hab
    have h₂ := sub_pos.mpr hac
    have h₃ := sub_pos.mpr hbc
    positivity
  let A : Plane := !₂[0,0]
  let B : Plane := !₂[a,0]
  let Z : Plane := !₂[t,Real.sqrt (b^2-t^2)]
  have p := square_dist A B
  have q := square_dist A Z
  have d := square_dist B Z
  change dist A B ^ 2 = (0-a)^2+(0-0)^2 at p
  change dist A Z ^ 2 = (0-t)^2+(0-Real.sqrt (b^2-t^2))^2 at q
  change dist B Z ^ 2 = (a-t)^2+(0-Real.sqrt (b^2-t^2))^2 at d
  refine ⟨A,B,Z,?_,?_,?_⟩
  · exact (sq_eq_sq₀ dist_nonneg ha.le).mp (by linarith only [p])
  · exact (sq_eq_sq₀ dist_nonneg hb.le).mp (by linarith only [q,Real.sq_sqrt hz])
  · exact (sq_eq_sq₀ dist_nonneg hc.le).mp (by linarith only [ht,d,Real.sq_sqrt hz])

variable {m : ℕ} {u v w : ℝ}


def Model (m : ℕ) (a b c : ℝ) : Prop :=
  ∃ x : Fin (2*m+1) → Plane, Arcs m x 0 ∧ Cq (distances x) = 1 ∧
    dist (x 0) (x (0+(m:Fin (2*m+1)))) = a ∧
    dist (x 0) (x (0-1)) = b ∧
    dist (x (0+(m:Fin (2*m+1)))) (x (0-1)) = c

variable {a b c : ℝ}

theorem block_capacity {x : Fin (2*m+1) → Plane}
    (hx : Arcs m x 0) (ha : dist (x 0) (x (0+(m:Fin (2*m+1)))) = a)
    (hb : dist (x 0) (x (0-1)) = b)
    (hc : dist (x (0+(m:Fin (2*m+1)))) (x (0-1)) = c)
    (upper : ∀ X Y Z : ℝ, X+Y+Z=1 → quad a b c X Y Z ≤ 1)
    (opt : ∃ X Y Z : ℝ, 0 ≤ X ∧ 0 ≤ Y ∧ 0 ≤ Z ∧ X+Y+Z=1 ∧ quad a b c X Y Z = 1) :
    Cq (distances x) = 1 := by
  obtain ⟨X,Y,Z,hX,hY,hZ,hs,eq⟩ := opt
  refine le_antisymm ?_ ?_
  · obtain ⟨p,hp,_⟩ := three_points (0:Fin (2*m+1)) (0+(m:Fin (2*m+1))) (0-1)
      X Y Z hX hY hZ hs
    unfold Cq
    rw [mul_comm, ← le_div_iff₀ (by norm_num : (0:ℝ)<2)]
    apply csSup_le
    · exact ⟨_,Set.mem_image_of_mem _ hp⟩
    · rintro _ ⟨z,hz,rfl⟩
      rw [le_div_iff₀ (by norm_num : (0:ℝ)<2),mul_comm]
      change objective x z ≤ 1
      rw [hx.quadratic rfl,ha,hb,hc]
      exact upper _ _ _ ((mass_sum rfl z 0).trans hz.2)
  · have lo := quad_le_Cq x 0 (0+(m:Fin (2*m+1))) (0-1) X Y Z hX hY hZ hs
    rw [ha,hb,hc,eq] at lo
    exact lo

theorem model_of_points (hm : 2 ≤ m) (A B Z : Plane)
    (hAB : dist A B = a) (hAZ : dist A Z = b) (hBZ : dist B Z = c)
    (upper : ∀ X Y Z : ℝ, X+Y+Z=1 → quad a b c X Y Z ≤ 1)
    (opt : ∃ X Y Z : ℝ, 0 ≤ X ∧ 0 ≤ Y ∧ 0 ≤ Z ∧ X+Y+Z=1 ∧ quad a b c X Y Z = 1) :
    Model m a b c := by
  let x : Fin (2*m+1) → Plane := fun i =>
    if i.val < m then A else if i.val < 2*m then B else Z
  have hA : x 0 = A := by simp only [x, Fin.val_zero, if_pos (show 0 < m by omega)]
  have hB : x (0+(m:Fin (2*m+1))) = B := by
    dsimp only [x]
    rw [zero_add,Fin.val_natCast,Nat.mod_eq_of_lt (by omega),if_neg (by omega),if_pos (by omega)]
  have hZ : x (0-1) = Z := by
    dsimp only [x]
    rw [← Transport.last_index m rfl 0,zero_add,← Nat.cast_add,Fin.val_natCast,
      Nat.mod_eq_of_lt (by omega),if_neg (by omega),if_neg (by omega)]
  have arcs : Arcs m x 0 := by
    constructor
    · intro j hj
      rw [hA]
      dsimp only [x]
      rw [zero_add,Fin.val_natCast,Nat.mod_eq_of_lt (by omega),if_pos hj]
    · intro j hj
      rw [hB]
      dsimp only [x]
      rw [zero_add,← Nat.cast_add,Fin.val_natCast,Nat.mod_eq_of_lt (by omega),
        if_neg (by omega),if_pos (by omega)]
  rw [← hA,← hB] at hAB
  rw [← hA,← hZ] at hAZ
  rw [← hB,← hZ] at hBZ
  exact ⟨x,arcs,block_capacity arcs hAB hAZ hBZ upper opt,hAB,hAZ,hBZ⟩

theorem Weights.planar (h : Weights u v w) (hm : 2 ≤ m) :
    Model m (side u v w) (side u w v) (side v w u) := by
  obtain ⟨p,q,r⟩ := h.metric
  have hb : 0 < side u w v := by linarith only [p,r]
  have hc : 0 < side v w u := by linarith only [p,q]
  obtain ⟨A,B,Z,hAB,hAZ,hBZ⟩ := realize h.range.1 hb hc r q p
  apply model_of_points hm A B Z hAB hAZ hBZ h.upper
  have hu := h.hu
  have hv := h.hv
  have hw := h.hw
  exact ⟨u/(u+v+w),v/(u+v+w),w/(u+v+w),by positivity,by positivity,
    by positivity,by field_simp,h.lower⟩

end OddCycle.Stability
