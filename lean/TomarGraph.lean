import TomarTransfer
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# The graph formulation of the odd-complement bound

This optional module uses the unordered SimpleGraph representation in
Tomar's PartII/Defs.lean. Its extra imports live in a private overlay.
-/
open Finset
open scoped Fin.NatCast
noncomputable section
namespace OddCycle.Tomar

def cycleCompl (n : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun i j => (i.val+1)%n ≠ j.val ∧ (j.val+1)%n ≠ i.val

instance (n : ℕ) : DecidableRel (cycleCompl n).Adj := by
  intro i j
  rw [cycleCompl,SimpleGraph.fromRel_adj]
  infer_instance

def edgeSum {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : V → V → ℝ) : ℝ :=
  ∑ e ∈ G.edgeFinset,
    Sym2.lift ⟨fun i j => (d i j+d j i)/2, fun i j => by simp only [add_comm]⟩ e

def Fk (m : ℕ) (d : Fin (2*m+1) → Fin (2*m+1) → ℝ) (k : Fin (2*m+1)) : ℝ :=
  ((m:ℝ)^2-1) * (∑ i, d i (finRotate (2*m+1) i)) -
    edgeSum (cycleCompl (2*m+1)) d - ((m:ℝ)-1) * ∑ j, d k j

variable {n m : ℕ}

theorem sorted_edges (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : Fin n → Fin n → ℝ) (hs : ∀ i j, d i j = d j i) :
    edgeSum G d = unordered (fun i j => if G.Adj i j then d i j else 0) := by
  let pairs := (univ : Finset (Fin n × Fin n)).filter (fun x => x.1 < x.2 ∧ G.Adj x.1 x.2)
  have he : unordered (fun i j => if G.Adj i j then d i j else 0) =
      ∑ x ∈ pairs, d x.1 x.2 := by
    unfold unordered pairs
    rw [sum_filter,Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases h : i < j <;> simp [h]
  rw [he,edgeSum]
  symm
  refine sum_bij (fun x _ => s(x.1,x.2)) ?_ ?_ ?_ ?_
  · intro x hx
    rw [SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet]
    exact (mem_filter.mp hx).2.2
  · intro x hx y hy hxy
    have h₁ := (mem_filter.mp hx).2.1
    have h₂ := (mem_filter.mp hy).2.1
    rcases Sym2.eq_iff.mp hxy with h|h
    · exact Prod.ext h.1 h.2
    · rw [h.1,h.2] at h₁
      exact (h₂.not_ge h₁.le).elim
  · intro e
    induction e using Sym2.ind with
    | h i j =>
      intro he'
      rw [SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet] at he'
      rcases lt_or_gt_of_ne he'.ne with h|h
      · exact ⟨(i,j),mem_filter.mpr ⟨mem_univ _,h,he'⟩,rfl⟩
      · exact ⟨(j,i),mem_filter.mpr ⟨mem_univ _,h,he'.symm⟩,Sym2.eq_swap⟩
  · intro x _
    simp only [Sym2.lift_mk]
    linarith only [hs x.1 x.2]

theorem half_edges (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : Fin n → Fin n → ℝ) (hs : ∀ i j, d i j = d j i) :
    edgeSum G d = (∑ i, ∑ j, if G.Adj i j then d i j else 0)/2 := by
  rw [sorted_edges G d hs]
  symm
  refine half_sum _ ?_ ?_
  · intro i j
    by_cases h : G.Adj i j
    · rw [if_pos h,if_pos h.symm,hs]
    · rw [if_neg h,if_neg (show ¬ G.Adj j i from fun h' => h h'.symm)]
  · intro i
    exact if_neg (G.loopless i)

variable [NeZero n]

theorem cycle_adj (hn : 3 ≤ n) (i j : Fin n) :
    (cycleCompl n).Adj i j ↔ i ≠ j ∧ i+1 ≠ j ∧ j+1 ≠ i := by
  have hi (x y : Fin n) : (x.val+1)%n ≠ y.val ↔ x+1 ≠ y := by
    have he : (x+1).val = (x.val+1)%n := by
      rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < n)]
    rw [← he]
    exact not_congr Fin.val_inj
  rw [cycleCompl,SimpleGraph.fromRel_adj,hi,hi]
  exact and_congr_right fun _ => ⟨fun h => h.elim id And.symm,Or.inl⟩

theorem distinct_neighbors (hn : 3 ≤ n) (i : Fin n) : i+1+1 ≠ i := by
  intro h
  have h₁ : (1:Fin n)+1 = 0 := add_left_cancel (a := i) (by rw [← add_assoc,h,add_zero])
  have h₂ := Fin.val_cast_of_lt (show 2<n by omega)
  rw [show ((2:ℕ):Fin n) = 1+1 by norm_num,h₁,Fin.val_zero] at h₂
  omega

theorem entry (hn : 3 ≤ n) (d : Fin n → Fin n → ℝ) (hd : ∀ i, d i i = 0) (i j : Fin n) :
    (if (cycleCompl n).Adj i j then d i j else 0) =
    d i j - (if i+1=j then d i j else 0) - (if j+1=i then d i j else 0) := by
  simp only [cycle_adj hn]
  by_cases h : i=j
  · subst j
    simp [hd]
  by_cases h₁ : i+1=j
  · subst j
    simp [distinct_neighbors hn i]
  by_cases h₂ : j+1=i <;> simp [h,h₁,h₂]

theorem edgeSum_complement (hn : 3 ≤ n) (d : Fin n → Fin n → ℝ)
    (hs : ∀ i j, d i j = d j i) (hd : ∀ i, d i i = 0) :
    edgeSum (cycleCompl n) d = allPairs d - sides d := by
  rw [half_edges _ d hs]
  simp only [entry hn d hd,sum_sub_distrib]
  rw [sum_comm (f := fun i j => if j+1=i then d i j else 0)]
  simp only [sum_ite_eq,mem_univ,if_true]
  have hr : ∑ j, d (j+1) j = ∑ j, d j (j+1) := sum_congr rfl fun j _ => hs _ _
  rw [hr,allPairs,sides]
  ring

theorem Fk_form (hm : 2 ≤ m) (d : Fin (2*m+1) → Fin (2*m+1) → ℝ)
    (hs : ∀ i j, d i j = d j i) (hd : ∀ i, d i i = 0) (k : Fin (2*m+1)) :
    Fk m d k = form m d k := by
  rw [Fk,edgeSum_complement (by omega) d hs hd,form,sides]
  simp only [finRotate_succ_apply]
  ring

/-- Exact planar premise of Tomar's Proposition 10.4. -/
theorem planar_MAX (hm : 2 ≤ m) (p : Fin (2*m+1) → ℝ × ℝ) (hp : IsConvexPolygon p) :
    ∃ k, 0 ≤ Fk m (fun i j => eucl (p i) (p j)) k := by
  obtain ⟨k,hk⟩ := planar_form hm p hp
  refine ⟨k,?_⟩
  rw [Fk_form hm]
  · exact hk
  · intro i j
    rw [← point_dist,← point_dist,dist_comm]
  · intro i
    rw [← point_dist,dist_self]

/-- Matrix transfer for the odd cycle complement. -/
theorem majorized_graph (hm : 2 ≤ m) (d : Fin (2*m+1) → Fin (2*m+1) → ℝ)
    (hs : ∀ i j, d i j = d j i) (hd : ∀ i, d i i = 0) (h : Majorized d) :
    edgeSum (cycleCompl (2*m+1)) d ≤ Lm m * Cq d := by
  rw [edgeSum_complement (by omega) d hs hd]
  exact majorized_bound hm d hs hd h

theorem metric_transfer {Y : Type*} [PseudoMetricSpace Y] (hm : 2 ≤ m)
    (x : Fin (2*m+1) → Y) (p : Fin (2*m+1) → ℝ × ℝ) (hp : IsConvexPolygon p)
    (hside : ∀ i, eucl (p i) (p (finRotate (2*m+1) i)) = dist (x i) (x (finRotate (2*m+1) i)))
    (hdom : ∀ i j, dist (x i) (x j) ≤ eucl (p i) (p j)) :
    edgeSum (cycleCompl (2*m+1)) (fun i j => dist (x i) (x j)) ≤
      Lm m * Cq (fun i j => dist (x i) (x j)) :=
  majorized_graph hm _ (fun _ _ => dist_comm _ _) (fun _ => dist_self _) ⟨p,hp,hside,hdom⟩

#print axioms edgeSum_complement
#print axioms planar_MAX
#print axioms majorized_graph
#print axioms metric_transfer
end OddCycle.Tomar
