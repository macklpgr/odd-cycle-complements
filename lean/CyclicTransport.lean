import Cycle
import Sixty

/-!
# Transport between indexed paths and cycles

The two path blocks partition all vertices. They also partition all oriented
sides by their starting vertex. The proofs below identify each score exactly.
-/
open Finset
open scoped Fin.NatCast
noncomputable section
namespace OddCycle
namespace Transport

variable {n : ℕ} [NeZero n]
variable {E : Type*} [PseudoMetricSpace E]

theorem rotation_sum (H : Fin n → ℝ) (i : Fin n) :
    ∑ j ∈ range n, H (i+(j:Fin n)) = ∑ k, H k := by
  rw [sum_range]
  simp only [Fin.cast_val_eq_self]
  exact Equiv.sum_comp (Equiv.addLeft i) H

theorem block_sum (m : ℕ) (hn : n = 2*m+1) (H : Fin n → ℝ) (i : Fin n) :
    (∑ j ∈ range m, H (i+(j:Fin n))) +
      (∑ j ∈ range (m+1), H (i+(m:Fin n)+(j:Fin n))) = ∑ k, H k := by
  rw [← rotation_sum H i]
  have h := sum_range_add (fun j => H (i+(j:Fin n))) m (m+1)
  rw [show m+(m+1) = n by omega] at h
  simpa only [Nat.cast_add, add_assoc] using h.symm

theorem last_index (m : ℕ) (hn : n = 2*m+1) (i : Fin n) :
    i+(m:Fin n)+(m:Fin n) = i-1 := by
  have hs : (m:Fin n)+(m:Fin n)+1 = 0 := by
    rw [← Nat.cast_add,← Nat.cast_succ,show (m+m).succ = n by omega,Fin.natCast_self]
  rw [eq_sub_iff_add_eq,add_assoc i,add_assoc i,hs,add_zero]

def capPath (m : ℕ) (p : Fin n → E) (i : Fin n) : ℕ → E := walk p (i+(m:Fin n))

omit [PseudoMetricSpace E] in
theorem cap_first (m : ℕ) (p : Fin n → E) (i : Fin n) :
    capPath m p i 0 = p (i+(m:Fin n)) := by simp [capPath, walk]

omit [PseudoMetricSpace E] in
theorem cap_last (m : ℕ) (hn : n = 2*m+1) (p : Fin n → E) (i : Fin n) :
    capPath m p i m = p (i-1) := by
  unfold capPath walk
  rw [last_index m hn]

theorem walk_edge (p : Fin n → E) (i : Fin n) (j : ℕ) :
    length p (i+(j:Fin n)) = Balanced.edge (walk p i) j := by
  simp only [length,Balanced.edge,walk,Nat.cast_add,Nat.cast_one,add_assoc]

theorem block_perimeter (m : ℕ) (hm : 0 < m) (hn : n = 2*m+1) (p : Fin n → E) (i : Fin n) :
    Balanced.perimeter m (walk p i) (capPath m p i) = perimeter p := by
  have h := block_sum m hn (length p) i
  simp only [walk_edge] at h
  have hf : (∑ j ∈ range m, Balanced.edge (walk p i) j) =
      Balanced.along (m-1) (walk p i) + dist (walk p i (m-1)) (capPath m p i 0) := by
    have hs := sum_range_succ (Balanced.edge (walk p i)) (m-1)
    rw [Nat.sub_add_cancel hm] at hs
    rw [hs, Balanced.edge, Nat.sub_add_cancel hm,cap_first]
    rfl
  have hq : (∑ j ∈ range (m+1), Balanced.edge (walk p (i+(m:Fin n))) j) =
      Balanced.along m (capPath m p i) + dist (walk p i 0) (capPath m p i m) := by
    rw [sum_range_succ, Balanced.edge]
    have h₀ : walk p (i+(m:Fin n)) (m+1) = walk p i 0 := by
      unfold walk
      rw [Nat.cast_succ, ← add_assoc,last_index m hn,sub_add_cancel,Nat.cast_zero,add_zero]
    rw [h₀, dist_comm (walk p i 0)]
    rfl
  rw [hf,hq] at h
  unfold Balanced.perimeter perimeter
  linarith only [h]

theorem block_row (m : ℕ) (hn : n = 2*m+1) (p : Fin n → E) (i : Fin n) (z : E) :
    Balanced.rowSum m (walk p i) (capPath m p i) z =
      ∑ j, dist (p j) z :=
  block_sum m hn (fun j => dist (p j) z) i

theorem twice_pairs (m : ℕ) (f q : ℕ → E) :
    2 * Balanced.totalPairs m f q =
    (∑ i ∈ range m, Balanced.rowSum m f q (f i)) +
      ∑ i ∈ range (m+1), Balanced.rowSum m f q (q i) := by
  have hs : (∑ i ∈ range m, Balanced.radial (m+1) q (f i)) =
      ∑ j ∈ range (m+1), Balanced.radial m f (q j) := by
    unfold Balanced.radial
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => dist_comm _ _
  unfold Balanced.totalPairs Balanced.rowSum
  rw [sum_add_distrib,sum_add_distrib,← Balanced.pairs_double,← Balanced.pairs_double]
  linarith only [hs]

theorem block_total (m : ℕ) (hn : n = 2*m+1) (p : Fin n → E) (i : Fin n) :
    Balanced.totalPairs m (walk p i) (capPath m p i) = total p := by
  have ht := twice_pairs m (walk p i) (capPath m p i)
  simp only [block_row m hn] at ht
  have hs := block_sum m hn (fun k => ∑ j, dist (p j) (p k)) i
  have hc := sum_comm (s := univ) (t := univ) (f := fun k j => dist (p j) (p k))
  unfold total
  unfold capPath walk at ht ⊢
  linarith only [ht,hs,hc]

theorem block_score (m : ℕ) (hm : 0 < m) (hn : n = 2*m+1) (p : Fin n → E) (i k : Fin n) :
    Balanced.score m (walk p i) (capPath m p i) (p k) = score m p k := by
  have hr : (∑ j, dist (p j) (p k)) = row p k :=
    sum_congr rfl fun j _ => dist_comm _ _
  rw [Balanced.score, block_perimeter m hm hn,block_total m hn,block_row m hn,hr]
  rfl

theorem average_score (m : ℕ) (hn : n = 2*m+1) (p : Fin n → E) :
    (∑ k, score m p k) = (n:ℝ)*(m:ℝ)^2*perimeter p - (4*(m:ℝ)-1)*total p := by
  have hn' : (n:ℝ) = 2*(m:ℝ)+1 := by exact_mod_cast hn
  simp only [score, sum_sub_distrib, sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,← mul_sum]
  unfold total row
  rw [hn']
  ring

theorem easy_score (m : ℕ) (hn : n = 2*m+1) (p : Fin n → E) (he : ¬ Hard m p) :
    ∃ k : Fin n, 0 ≤ score m p k := by
  have h : (∑ _k : Fin n, (0:ℝ)) ≤ ∑ k, score m p k := by
    rw [sum_const_zero, average_score m hn]
    exact sub_nonneg.mpr (le_of_not_gt he)
  obtain ⟨k,_,hk⟩ := exists_le_of_sum_le univ_nonempty h
  exact ⟨k,hk⟩

theorem score_of_energy (m : ℕ) (hm : 0 < m) (hn : n = 2*m+1)
    (p : Fin n → Plane) (i : Fin n) (he : 0 ≤ splitEnergy m p i) :
    ∃ k : Fin n, 0 ≤ score m p k := by
  have h := Balanced.energy_le_max m hm (walk p i) (capPath m p i)
  rw [cap_first,cap_last m hn,block_score m hm hn,block_score m hm hn] at h
  rcases le_max_iff.mp (he.trans h) with hu|hv
  · exact ⟨i+(m:Fin n), hu⟩
  · exact ⟨i-1, hv⟩

end Transport

/-- From a verified split on the strict exceptional class to MAX(m). -/
theorem split_to_max {m₀ : ℕ} (hm₀ : 2 ≤ m₀) (hs : SplitFrom m₀) : MaxFrom m₀ := by
  intro m n inst hm hn p hp
  by_cases he : Hard m p
  · obtain ⟨i,_,hi⟩ := hs m n hm hn p hp he
    exact Transport.score_of_energy m (by omega) hn p i hi
  · exact Transport.easy_score m hn p he

#print axioms Transport.block_score
#print axioms Transport.average_score
#print axioms split_to_max
end OddCycle
