import RigidityScalar

/-! # Optimizing over arbitrary probabilities on three constant arcs -/
open Finset
open scoped Fin.NatCast
noncomputable section
namespace OddCycle.Tomar.Rigid

variable {m n : ℕ} [NeZero n] {Y : Type*} [MetricSpace Y]
variable {x : Fin n → Y} {i : Fin n} {σ : ℝ}

omit [NeZero n] in
theorem three_points (i j k : Fin n) (X Y Z : ℝ) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hZ : 0 ≤ Z) (hs : X+Y+Z=1) :
    ∃ w ∈ probVec (Fin n), ∀ H : Fin n → ℝ, ∑ u, w u * H u = X*H i + Y*H j + Z*H k := by
  let w := fun u => (if u=i then X else 0) + (if u=j then Y else 0) + (if u=k then Z else 0)
  refine ⟨w,⟨?_,?_⟩,?_⟩
  · intro u
    dsimp only [w]
    split_ifs <;> positivity
  · simpa [w,sum_add_distrib] using hs
  · intro H
    simp [w,add_mul,ite_mul,sum_add_distrib]

omit [NeZero n] in
theorem quad_le_Cq (x : Fin n → Y) (i j k : Fin n) (X Y Z : ℝ)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z) (hs : X+Y+Z=1) :
    quad (dist (x i) (x j)) (dist (x i) (x k)) (dist (x j) (x k)) X Y Z ≤
      Cq (distances x) := by
  obtain ⟨w,hw,hsum⟩ := three_points i j k X Y Z hX hY hZ hs
  let H := fun u => ∑ v, w v * dist (x u) (x v)
  have ho : objective x w = 2*∑ u, w u * H u := by simp only [objective,H,mul_sum,mul_assoc]
  have hH (u : Fin n) : H u = X * dist (x u) (x i) + Y * dist (x u) (x j) +
      Z * dist (x u) (x k) := hsum (fun v => dist (x u) (x v))
  refine le_trans (le_of_eq ?_) (le_Cq (distances x) w hw)
  change _ = objective x w
  rw [ho,hsum H,hH,hH,hH,dist_self,dist_self,dist_self,
    dist_comm (x j) (x i),dist_comm (x k) (x i),dist_comm (x k) (x j),quad]
  ring

theorem Arcs.extremal (hm : 2 ≤ m) (hn : n = 2*m+1) (hx : Arcs m x i)
    (he : total x - perimeter x = Lm m * Cq (distances x)) :
    Extremal m x i (Cq (distances x)) := by
  rw [hx.complement (by omega) hn,graph_formula] at he
  exact ⟨hx,extremal_lengths m _ _ _ _ dist_nonneg dist_nonneg
    (quad_le_Cq x i (i+(m:Fin n)) (i-1)) (mul_left_cancel₀ (Lm_pos hm).ne' he)⟩

theorem Extremal.value (hm : 0 < m) (hn : n = 2*m+1) (hx : Extremal m x i σ) :
    total x - perimeter x = Lm m * σ := by
  rw [hx.1.complement hm hn,hx.2.1,hx.2.2.1,hx.2.2.2,graph_formula,class_optimum]

theorem Extremal.deficit (hn : n = 2*m+1) (hx : Extremal m x i σ)
    (w : Fin n → ℝ) (hw : w ∈ probVec (Fin n)) :
    σ - objective x w =
      long m σ*(mass m w i-mass m w (i+(m:Fin n)))^2 +
      (4*short m σ-long m σ)*(w (i-1)-ν m)^2 := by
  rw [hx.1.quadratic hn,hx.2.1,hx.2.2.1,hx.2.2.2]
  exact Rigid.deficit m σ _ _ _ ((mass_sum hn w i).trans hw.2)

theorem Extremal.maximizers (hn : n = 2*m+1) (hσ : 0 < σ) (hx : Extremal m x i σ)
    (w : Fin n → ℝ) (hw : w ∈ probVec (Fin n)) :
    objective x w ≤ σ ∧ (objective x w = σ ↔ OptimalMass m i w) := by
  rw [hx.1.quadratic hn,hx.2.1,hx.2.2.1,hx.2.2.2]
  exact best_classes m hσ _ _ _ ((mass_sum hn w i).trans hw.2)

theorem Extremal.scale (hn : n = 2*m+1) (hσ : 0 < σ) (hx : Extremal m x i σ) :
    Cq (distances x) = σ := by
  have hν := ν_pos m
  have hμ := hν.trans_le (ν_le_μ m)
  have hsum : μ m+μ m+ν m = 1 := by linarith only [μν_sum m]
  refine le_antisymm ?_ ?_
  · obtain ⟨w,hw,_⟩ := three_points i (i+(m:Fin n)) (i-1) _ _ _ hμ.le hμ.le hν.le hsum
    unfold Cq
    rw [mul_comm, ← le_div_iff₀ (by norm_num : (0:ℝ)<2)]
    apply csSup_le
    · exact ⟨_,Set.mem_image_of_mem _ hw⟩
    · rintro _ ⟨v,hv,rfl⟩
      rw [le_div_iff₀ (by norm_num : (0:ℝ)<2),mul_comm]
      exact (hx.maximizers hn hσ v hv).1
  · have h := quad_le_Cq x i (i+(m:Fin n)) (i-1) _ _ _ hμ.le hμ.le hν.le hsum
    rwa [hx.2.1,hx.2.2.1,hx.2.2.2,class_optimum] at h

#print axioms Arcs.extremal
#print axioms Extremal.value
#print axioms Extremal.deficit
#print axioms Extremal.maximizers
#print axioms Extremal.scale
end OddCycle.Tomar.Rigid
