import Directional
import MonotoneArc

/-!
# Vertical imbalance of a projected extreme

The more distant vertical extremum can be joined to the selected horizontal
peak along an arc monotone in the horizontal coordinate. A signed sum of
positive vertical increments detects at least the vertical displacement.
-/
open Finset
open scoped Fin.NatCast
noncomputable section
namespace OddCycle
variable {n : ℕ} [NeZero n] {p : Fin n → Plane} (F : Frame p)

theorem sign_abs {s : ℝ} (h : s^2 = 1) : |s| = 1 := by
  rw [← Real.sqrt_sq_eq_abs,h,Real.sqrt_one]

theorem tilt_mul (t b L : ℝ) (hL : 0 ≤ L) : L * tilt t b = tilt (L*t) (L*b) := by
  rcases hL.eq_or_lt with h|h
  · simp [← h,tilt]
  unfold tilt
  have he : 0 ≤ L*t ↔ 0 ≤ t := mul_nonneg_iff_of_pos_left h
  have hm : L * max 0 b = max 0 (L*b) := by
    rcases le_total 0 b with hb|hb
    · rw [max_eq_right hb,max_eq_right (mul_nonneg h.le hb)]
    · rw [max_eq_left hb,max_eq_left (mul_nonpos_of_nonneg_of_nonpos h.le hb),mul_zero]
  simp only [he]
  split <;> simp [hm]

theorem arc_ineq (x y : Fin n → ℝ) (a b : Fin n)
    (h : ∀ i ∈ between a b, x i ≤ x (i+1)) :
    2*(y b-y a) ≤ (∑ i, tilt (x (i+1)-x i) (y (i+1)-y i)) + rise y := by
  have he : y b - y a = ∑ i, if i ∈ between a b then (y (i+1)-y i) else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,between_sum]
  rw [he,mul_sum,rise,← sum_add_distrib]
  refine sum_le_sum (fun i _ => ?_)
  by_cases hi : i ∈ between a b
  · rw [if_pos hi,tilt,if_pos (sub_nonneg.mpr (h i hi))]
    linarith only [le_max_right 0 (y (i+1)-y i)]
  · rw [if_neg hi,tilt]
    split <;> linarith only [le_max_left 0 (y (i+1)-y i)]

theorem signed_rise (hp : BoundaryOrder p) (Y : Coord) {b : ℝ} (hb : b^2=1) :
    rise (fun i => b*Y (p i)) = span (fun i => Y (p i)) := by
  let v := fun i => b*Y (p i)
  have hv : ∀ c, Run {i | c < v i} := hp (b • Y)
  have eq : 2*span v = 2*span (fun i => Y (p i)) := by
    rw [← variation _ hv,← variation _ (hp Y)]
    exact sum_congr rfl fun i _ => by
      dsimp only [v]
      rw [← mul_sub,abs_mul,sign_abs hb,one_mul]
  change rise v = _
  rw [rise_eq _ hv]
  change span v = _
  linarith only [eq]

theorem Frame.arc_bound (hp : BoundaryOrder p) {s t : ℝ} (ht : t^2=1) (a b : Fin n)
    (h : ∀ i ∈ between a b, s*F.X (p i) ≤ s*F.X (p (i+1))) :
    2*(t*F.Y (p b) - t*F.Y (p a)) - span (fun i => F.Y (p i)) ≤
      perimeter p * avg F.w (fun i => tilt (s*F.x i) (t*F.y i)) := by
  have ha := arc_ineq _ (fun i => t*F.Y (p i)) a b h
  rw [signed_rise hp F.Y ht] at ha
  apply sub_le_iff_le_add.mpr
  refine ha.trans (add_le_add (le_of_eq ?_) le_rfl)
  rw [avg,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_assoc,F.mass,tilt_mul _ _ _ (show 0 ≤ length p i from dist_nonneg),
    mul_left_comm (length p i) s,mul_left_comm (length p i) t,F.dx,F.dy,mul_sub,mul_sub]

theorem Frame.tilt_at (hp : BoundaryOrder p) {ε : ℝ} (hε : ε^2=1) (z j : Fin n)
    (hz : ∀ i, ε*F.X (p i) ≤ ε*F.X (p z)) :
    ∃ s t : ℝ, s^2=1 ∧ t^2=1 ∧
      2*|F.Y (p z)-F.Y (p j)| - span (fun i => F.Y (p i)) ≤
       perimeter p * avg F.w (fun i => tilt (s*F.x i) (t*F.y i)) := by
  obtain ⟨t,ht,hy⟩ : ∃ t : ℝ, t^2=1 ∧ |F.Y (p z)-F.Y (p j)|=t*F.Y (p z)-t*F.Y (p j) := by
    rcases le_total 0 (F.Y (p z)-F.Y (p j)) with h|h
    · exact ⟨1,by norm_num,by rw [abs_of_nonneg h,one_mul,one_mul]⟩
    · exact ⟨-1,by norm_num,by rw [abs_of_nonpos h]; ring⟩
  have hr : ∀ c, Run {i | c < ε * F.X (p i)} := hp (ε • F.X)
  rcases monotone_arc _ hr z j hz with h|h
  · exact ⟨ε,t,hε,ht,by rw [hy]; exact F.arc_bound hp ht j z h⟩
  · refine ⟨-ε,-t,by rw [neg_sq,hε],by rw [neg_sq,ht],?_⟩
    rw [hy,show t*F.Y (p z)-t*F.Y (p j) = -t*F.Y (p j)- -t*F.Y (p z) by ring]
    apply F.arc_bound hp (by rw [neg_sq,ht])
    intro i hi
    rw [neg_mul,neg_mul,neg_le_neg_iff]
    exact h i hi

#print axioms Frame.tilt_at
end OddCycle
