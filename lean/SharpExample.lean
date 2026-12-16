import SpikePolygon

/-! # A convex pentagon with right-angle bound and negative finite energy -/
open scoped Fin.NatCast RealInnerProductSpace
noncomputable section
namespace OddCycle.Spike
open Balanced Balanced.Single

/-- The vertices are (1/10,−1/10), (0,0), (−1,0), (−1,0), (0,−1). -/
def pentagon : Fin 5 → Plane :=
  polygon 2 !₂[(1:ℝ)/10,-(1:ℝ)/10] 0 !₂[-1,0] !₂[0,-1]

theorem pentagon_eq : examplePolygon 1 first (second 0) (1/25) = pentagon := by
  have hq : second 0 = !₂[(0:ℝ),1] := by norm_num [second]
  have h₁ : -first = !₂[(-1:ℝ),0] := by
    ext i
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · rfl
    · change -(0:ℝ)=0
      norm_num
  have h₂ : -second 0 = !₂[(0:ℝ),-1] := by
    rw [hq]
    ext i
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · change -(0:ℝ)=0
      norm_num
    · rfl
  have h₃ : vertex 1 first (second 0) (1/25) = !₂[(1:ℝ)/10,-(1:ℝ)/10] := by
    rw [vertex,direction,hq,show alpha 1=5/2 by norm_num [alpha,A,beta],
      show gamma 1=5/2 by norm_num [gamma,B,beta]]
    ext i
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · change (1/25:ℝ)*(5/2*1-5/2*0)=1/10
      norm_num
    · change (1/25:ℝ)*(5/2*0-5/2*1)= -1/10
      norm_num
  rw [examplePolygon,h₃,h₁,h₂]
  rfl

theorem right_fails :
    BoundaryOrder pentagon ∧ Valid 2 (Real.pi/2) pentagon 0 ∧ splitEnergy 2 pentagon 0 < 0 := by
  obtain ⟨hp,hq,hc⟩ := units 0 le_rfl zero_le_one
  rw [← pentagon_eq]
  apply counter 1 (by decide) first (second 0) _ _ hp hq hc.ge (hc.trans_lt zero_lt_one)
  · exact ⟨by positivity,by linarith only [Real.pi_pos]⟩
  · rw [Real.cos_pi_div_two,hc]
  · norm_num
  · have hn := direction_sq first (second 0) (alpha 1) (gamma 1) hp hq
    rw [hc] at hn
    have hr : ‖direction first (second 0) (alpha 1) (gamma 1)‖^2 = 25/2 := by
      rw [hn]
      norm_num [alpha,gamma,A,B,beta]
    have hp' : 7/2 < ‖direction first (second 0) (alpha 1) (gamma 1)‖ := by
      apply (sq_lt_sq₀ (by norm_num : (0:ℝ)≤7/2) (norm_nonneg _)).mp
      rw [hr]
      norm_num
    have hg : gamma 1=5/2 := by norm_num [gamma,B,beta]
    have hk : cost 1=3 := by norm_num [cost,C]
    linarith only [hk,hp',congrArg
      (fun r : ℝ => r*‖direction first (second 0) (alpha 1) (gamma 1)‖) hg]

#print axioms pentagon_eq
#print axioms right_fails
end OddCycle.Spike
