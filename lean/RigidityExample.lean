import RigidityStrict
import SingleCAT0

/-! # Exact Euclidean attainment at every size and every positive scale -/
open CapsetPaper.Geom
open scoped Fin.NatCast
noncomputable section
namespace OddCycle.Tomar
open Rigid

namespace Triangle

def A : Plane := !₂[0,0]
def B (a : ℝ) : Plane := !₂[a,0]
def K (a b : ℝ) : Plane := !₂[a/2,Real.sqrt (b^2-(a/2)^2)]

private theorem d2 (x y : Plane) : dist x y ^ 2 = (x 0-y 0)^2+(x 1-y 1)^2 := by
  rw [dist_eq_norm,EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
  simp only [Real.norm_eq_abs,sq_abs,PiLp.sub_apply]

theorem lengths (a b : ℝ) (ha : 0 < a) (hb : a < 2*b) :
    dist A (B a) = a ∧ dist A (K a b) = b ∧ dist (B a) (K a b) = b := by
  have hb' : 0 < b := by linarith
  have hh : 0 ≤ b^2-(a/2)^2 :=
    sub_nonneg.mpr ((sq_le_sq₀ (by positivity) hb'.le).mpr (by linarith))
  have h₁ := d2 A (B a)
  have h₂ := d2 A (K a b)
  have h₃ := d2 (B a) (K a b)
  change dist A (B a)^2 = (0-a)^2+(0-0)^2 at h₁
  change dist A (K a b)^2 = (0-a/2)^2+(0-Real.sqrt (b^2-(a/2)^2))^2 at h₂
  change dist (B a) (K a b)^2 = (a-a/2)^2+(0-Real.sqrt (b^2-(a/2)^2))^2 at h₃
  constructor
  · exact (sq_eq_sq₀ dist_nonneg ha.le).mp (by linarith only [h₁])
  constructor
  · exact (sq_eq_sq₀ dist_nonneg hb'.le).mp (by linarith only [h₂,Real.sq_sqrt hh])
  · exact (sq_eq_sq₀ dist_nonneg hb'.le).mp (by linarith only [h₃,Real.sq_sqrt hh])

def exampleMap (m : ℕ) (σ : ℝ) (i : Fin (2*m+1)) : Plane :=
  if i.val < m then A else if i.val < 2*m then B (long m σ) else K (long m σ) (short m σ)

theorem extremal {m : ℕ} (hm : 2 ≤ m) {σ : ℝ} (hσ : 0 < σ) :
    Extremal m (exampleMap m σ) 0 σ := by
  have hA : exampleMap m σ 0 = A := by
    rw [exampleMap, Fin.val_zero, if_pos (by omega)]
  have hB : exampleMap m σ (0+(m:Fin (2*m+1))) = B (long m σ) := by
    rw [zero_add,exampleMap,Fin.val_natCast,Nat.mod_eq_of_lt (by omega),if_neg (by omega),
      if_pos (by omega)]
  have hK : exampleMap m σ (0-1) = K (long m σ) (short m σ) := by
    rw [← Transport.last_index m rfl 0,zero_add,← Nat.cast_add,exampleMap,Fin.val_natCast,
      Nat.mod_eq_of_lt (by omega),if_neg (by omega),if_neg (by omega)]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro j hj
    rw [hA,zero_add,exampleMap,Fin.val_natCast,Nat.mod_eq_of_lt (by omega),if_pos hj]
  · intro j hj
    rw [hB,zero_add,← Nat.cast_add,exampleMap,Fin.val_natCast,Nat.mod_eq_of_lt (by omega),
      if_neg (by omega),if_pos (by omega)]
  · rw [hK,hB,hA]
    exact lengths _ _ (deficit_pos m hσ).1 (long_lt m hσ)

end Triangle

theorem euclidean_attainment {m : ℕ} (hm : 2 ≤ m) {σ : ℝ} (hσ : 0 < σ) :
    IsCAT0 Plane ∧
    ∃ x : Fin (2*m+1) → Plane, Cq (distances x) = σ ∧
      edgeSum (cycleCompl (2*m+1)) (distances x) = Lm m * σ ∧
      ∀ w ∈ probVec (Fin (2*m+1)), objective x w = σ ↔ OptimalMass m 0 w := by
  have hi := Triangle.extremal hm hσ
  refine ⟨(Balanced.Single.inner_comparison Plane).cat0, _, hi.scale rfl hσ, ?_,
    fun w hw => (hi.maximizers rfl hσ w hw).2⟩
  rw [edgeSum_complement (by omega) (distances (Triangle.exampleMap m σ))
    (fun _ _ => dist_comm _ _) (fun _ => dist_self _)]
  exact hi.value (by omega) rfl

#print axioms Triangle.extremal
#print axioms euclidean_attainment
end OddCycle.Tomar
