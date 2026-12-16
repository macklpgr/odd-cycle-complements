import Full
import RigidityCycle
import RigidityMass

/-!
# Rigidity in the CAT(0) odd-complement inequality

Equality is equivalent to two consecutive constant m-arcs and one
singleton at the prescribed three distances. Arbitrary probabilities
have an exact deficit formula depending only on the three class masses.
-/
open CapsetPaper CapsetPaper.Geom
open Finset
open scoped Fin.NatCast
noncomputable section
namespace OddCycle.Tomar
open Rigid

variable {m : ℕ} {Y : Type*} [MetricSpace Y]

theorem majorized_rigidity (hm : 2 ≤ m) (x : Fin (2*m+1) → Y)
    (h : Majorized (distances x)) (hc : 0 < Cq (distances x)) :
    edgeSum (cycleCompl (2*m+1)) (distances x) = Lm m * Cq (distances x) ↔
      ∃ i, Extremal m x i (Cq (distances x)) := by
  rw [edgeSum_complement (by omega) (distances x) (fun _ _ => dist_comm _ _) (fun _ => dist_self _)]
  constructor
  · intro he
    obtain ⟨i,hi⟩ := majorized_arcs hm x h hc he
    exact ⟨i,hi.extremal hm rfl he⟩
  · rintro ⟨i,hi⟩
    exact hi.value (by omega) rfl

theorem cat0_rigidity (hm : 2 ≤ m) (hY : IsCAT0 Y) (x : Fin (2*m+1) → Y)
    (hx : ∃ i j, x i ≠ x j) :
    edgeSum (cycleCompl (2*m+1)) (distances x) = Lm m * Cq (distances x) ↔
      ∃ i, Extremal m x i (Cq (distances x)) ∧
        ∀ w ∈ probVec (Fin (2*m+1)),
          (objective x w = Cq (distances x) ↔ OptimalMass m i w) := by
  have hc := positive_scale x hx
  have h : Majorized (distances x) := PartII.Maj.polygon_majorization Y hY (2*m) x
  rw [majorized_rigidity hm x h hc]
  exact ⟨fun ⟨i,hi⟩ => ⟨i,hi,fun w hw => (hi.maximizers rfl hc w hw).2⟩,
    fun ⟨i,hi,_⟩ => ⟨i,hi⟩⟩

/-- Expanded normalization with the graph, distances and maximizing masses. -/
theorem cat0_normalized (hm : 2 ≤ m) (hY : IsCAT0 Y) (x : Fin (2*m+1) → Y)
    (hc : Cq (fun i j => dist (x i) (x j)) = 1) :
    edgeSum (cycleCompl (2*m+1)) (fun i j => dist (x i) (x j)) = Lm m ↔
      ∃ i : Fin (2*m+1),
        (∀ j : ℕ, j < m → x (i+(j:Fin (2*m+1))) = x i) ∧
        (∀ j : ℕ, j < m → x (i+(m:Fin (2*m+1))+(j:Fin (2*m+1))) =
          x (i+(m:Fin (2*m+1)))) ∧
        dist (x i) (x (i+(m:Fin (2*m+1)))) =
          (2*(m:ℝ)+1)*(2*(m:ℝ)+3)/(4*((m:ℝ)+1)^2) ∧
        dist (x i) (x (i-1)) = (2*(m:ℝ)+3)/(4*((m:ℝ)+1)) ∧
        dist (x (i+(m:Fin (2*m+1)))) (x (i-1)) = (2*(m:ℝ)+3)/(4*((m:ℝ)+1)) ∧
        ∀ w ∈ probVec (Fin (2*m+1)),
          (2*∑ j, ∑ k, w j*w k*dist (x j) (x k) = 1 ↔
            (∑ j ∈ range m, w (i+(j:Fin (2*m+1)))) = ((m:ℝ)+1)/(2*(m:ℝ)+3) ∧
            (∑ j ∈ range m, w (i+(m:Fin (2*m+1))+(j:Fin (2*m+1)))) =
              ((m:ℝ)+1)/(2*(m:ℝ)+3) ∧
            w (i-1) = 1/(2*(m:ℝ)+3)) := by
  change Cq (distances x) = 1 at hc
  have h : Majorized (distances x) := PartII.Maj.polygon_majorization Y hY (2*m) x
  have he := majorized_rigidity hm x h (by rw [hc]; exact zero_lt_one)
  rw [hc, mul_one] at he
  have hi : (∃ i, Extremal m x i 1) ↔
      ∃ i, Extremal m x i 1 ∧ ∀ w ∈ probVec (Fin (2*m+1)),
        (objective x w = 1 ↔ OptimalMass m i w) :=
    ⟨fun ⟨i,hi⟩ => ⟨i,hi,fun w hw => (hi.maximizers rfl zero_lt_one w hw).2⟩,
    fun ⟨i,hi,_⟩ => ⟨i,hi⟩⟩
  simpa only [Extremal,Arcs,long,short,mul_one,objective,OptimalMass,mass,μ,ν,
    and_assoc,distances] using he.trans hi

theorem cat0_equality_criterion (hm : 2 ≤ m) (hY : IsCAT0 Y) (x : Fin (2*m+1) → Y)
    (hx : ∃ i j, x i ≠ x j) :
    edgeSum (cycleCompl (2*m+1)) (distances x) = Lm m * Cq (distances x) ↔
      ∃ σ > 0, ∃ i, Extremal m x i σ := by
  rw [cat0_rigidity hm hY x hx]
  constructor
  · rintro ⟨i,hi,_⟩
    exact ⟨_,positive_scale x hx,i,hi⟩
  · rintro ⟨σ,hσ,i,hi⟩
    rw [hi.scale rfl hσ]
    exact ⟨i,hi,fun w hw => (hi.maximizers rfl hσ w hw).2⟩

#print axioms majorized_rigidity
#print axioms cat0_rigidity
#print axioms cat0_normalized
#print axioms cat0_equality_criterion
end OddCycle.Tomar
