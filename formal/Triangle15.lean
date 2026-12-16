import PeakSplit

/-!
# Fifteen vertices, three noncollinear sites

There are seven copies of A, seven of B, then C. The three side lengths are
48,25,25. This tests both the strict exceptional hypothesis and the allowance
of repeated vertices in the formal statement.
-/
open Finset
noncomputable section
namespace OddCycle.Triangle15

def A : Plane := !₂[0,0]
def B : Plane := !₂[48,0]
def C : Plane := !₂[24,7]
def p (i : Fin 15) := if i.val < 7 then A else if i.val < 14 then B else C

def mask (a b c : Bool) (i : Fin 15) : Bool :=
  if i.val < 7 then a else if i.val < 14 then b else c

theorem masks (a b c : Bool) : Run {i | mask a b c i} := by
  cases a <;> cases b <;> cases c
  · exact ⟨0,0,by decide,by decide⟩
  · exact ⟨14,1,by decide,by decide⟩
  · exact ⟨7,7,by decide,by decide⟩
  · exact ⟨7,8,by decide,by decide⟩
  · exact ⟨0,7,by decide,by decide⟩
  · exact ⟨14,8,by decide,by decide⟩
  · exact ⟨0,14,by decide,by decide⟩
  · exact ⟨0,15,by decide,by decide⟩

theorem boundary : BoundaryOrder p := by
  intro X c
  have h : {i | c < X (p i)} =
      {i | mask (decide (c < X A)) (decide (c < X B)) (decide (c < X C)) i} := by
    ext i
    simp only [Set.mem_setOf_eq,mask,p]
    split_ifs <;> simp
  rw [h]
  exact masks _ _ _

theorem d2 (x y : Plane) : dist x y ^ 2 =
    (x 0 - y 0)^2 + (x 1 - y 1)^2 := by
  rw [dist_eq_norm,EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
  simp only [Real.norm_eq_abs,sq_abs,PiLp.sub_apply]

theorem ab : dist A B = 48 := by
  have h := d2 A B
  change dist A B ^ 2 = ((0:ℝ)-48)^2 + (0-0)^2 at h
  nlinarith only [h,show 0 ≤ dist A B from dist_nonneg]

theorem ac : dist A C = 25 := by
  have h := d2 A C
  change dist A C ^ 2 = ((0:ℝ)-24)^2 + (0-7)^2 at h
  nlinarith only [h,show 0 ≤ dist A C from dist_nonneg]

theorem bc : dist B C = 25 := by
  have h := d2 B C
  change dist B C ^ 2 = ((48:ℝ)-24)^2 + (0-7)^2 at h
  nlinarith only [h,show 0 ≤ dist B C from dist_nonneg]

theorem cluster_sum (f : Plane → ℝ) : ∑ i, f (p i) = 7 * f A + 7 * f B + f C := by
  norm_num [sum_all,Finset.sum_range_succ,p,Fin.val_natCast]
  ring

theorem circumference : perimeter p = 98 := by
  have ca := (dist_comm C A).trans ac
  norm_num [perimeter,sum_all,Finset.sum_range_succ,length,p,Fin.val_natCast,
    Fin.val_add,ab,bc,ca]

theorem pairs : total p = 2702 := by
  unfold total
  rw [cluster_sum (fun x => ∑ j, dist x (p j)),cluster_sum (dist A),cluster_sum (dist B),
    cluster_sum (dist C)]
  norm_num [dist_comm B A,dist_comm C A,dist_comm C B,ab,bc,ac]

theorem exceptional : Hard 7 p := by
  norm_num [Hard,circumference,pairs]

theorem conclusion : ∃ i, 0 ≤ splitTest 7 p i ∧ 0 ≤ splitEnergy 7 p i :=
  split_seven 7 15 le_rfl rfl p boundary exceptional

#print axioms boundary
#print axioms exceptional
#print axioms conclusion
end OddCycle.Triangle15
