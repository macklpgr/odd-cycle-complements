import RigidityData
import RigiditySplit

/-!
# Transfer of equality and the consecutive arcs

The uniform probability forces strict membership in the exceptional class.
The comparison with a planar majorant is exact entry by entry at equality.
-/
open Finset
open scoped Fin.NatCast
noncomputable section
namespace OddCycle.Tomar.Rigid
open Transport

variable {m n : ℕ} [NeZero n] {Y : Type*} [MetricSpace Y]

theorem uniform_bound (d : Fin n → Fin n → ℝ) :
    allPairs d ≤ (n:ℝ)^2/4*Cq d := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  let w := fun _ : Fin n => 1/(n:ℝ)
  have hw : w ∈ probVec (Fin n) := by
    refine ⟨fun _ => by dsimp [w]; positivity,?_⟩
    simp only [w, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have h := le_Cq d w hw
  simp only [w, ← mul_sum] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ (n:ℝ)^2/4 by positivity))
  unfold allPairs
  apply le_of_eq
  field_simp
  ring

theorem positive_scale (x : Fin n → Y) (hx : ∃ i j, x i ≠ x j) :
    0 < Cq (distances x) := by
  obtain ⟨i,j,hij⟩ := hx
  have ht : 0 < ∑ i, ∑ j, distances x i j := by
    have h₁ : distances x i j ≤ ∑ k, distances x i k :=
      single_le_sum (fun k _ => dist_nonneg) (mem_univ j)
    have h₂ : ∑ k, distances x i k ≤ ∑ i, ∑ k, distances x i k :=
      single_le_sum (f := fun u => ∑ v, distances x u v) (fun _ _ => sum_nonneg fun _ _ => dist_nonneg) (mem_univ i)
    exact (dist_pos.mpr hij).trans_le (h₁.trans h₂)
  have hp := (div_pos ht (by norm_num : (0:ℝ)<2)).trans_le (uniform_bound (distances x))
  exact pos_of_mul_pos_right hp (by positivity)

theorem hard_gap (hm : 2 ≤ m) (hn : n = 2*m+1) (d : Fin n → Fin n → ℝ)
    (he : allPairs d - sides d = Lm m * Cq d) :
    (n:ℝ)*((m:ℝ)-1)/(4*((m:ℝ)+1))*Cq d ≤
      (4*(m:ℝ)-1)*allPairs d - (n:ℝ)*(m:ℝ)^2*sides d := by
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (n:ℝ) = 2*(m:ℝ)+1 := by exact_mod_cast hn
  have hpos : 0 ≤ (n:ℝ)*(m:ℝ)^2-(4*(m:ℝ)-1) := by
    rw [hn']
    linarith only [mul_nonneg (sub_nonneg.mpr hm') (sq_nonneg ((m:ℝ)+1)), sq_nonneg (m:ℝ), hm']
  have hconst : (n:ℝ)*((m:ℝ)-1)/(4*((m:ℝ)+1))*Cq d =
      (n:ℝ)*(m:ℝ)^2*(Lm m*Cq d) -
        ((n:ℝ)*(m:ℝ)^2-(4*(m:ℝ)-1))*((n:ℝ)^2/4*Cq d) := by
    rw [Lm, hn']
    field_simp
    ring
  rw [hconst, ← he]
  linarith only [mul_le_mul_of_nonneg_left (uniform_bound d) hpos]

theorem hard (hm : 2 ≤ m) (hn : n = 2*m+1) (x : Fin n → Y)
    (hc : 0 < Cq (distances x)) (he : total x - perimeter x = Lm m * Cq (distances x)) :
    Hard m x := by
  have hm' : (1:ℝ) < m := by exact_mod_cast hm
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hp : 0 < (n:ℝ)*((m:ℝ)-1)/(4*((m:ℝ)+1))*Cq (distances x) :=
    mul_pos (div_pos (mul_pos hn' (sub_pos.mpr hm')) (by positivity)) hc
  exact sub_pos.mp (hp.trans_le (hard_gap hm hn _ he))

theorem form_nonpos (hm : 2 ≤ m) (hn : n = 2*m+1) (x : Fin n → Y)
    (he : total x - perimeter x = Lm m * Cq (distances x)) (k : Fin n) :
    score m x k ≤ 0 := by
  have hp : 0 < m := by omega
  have hw : witness m k ∈ probVec (Fin n) :=
    ⟨witness_nonneg m hp k, witness_normalized m hp hn k⟩
  change form m (distances x) k ≤ 0
  rw [← matrix_identity hp (distances x) (fun _ _ => dist_comm _ _) (fun _ => dist_self _) k]
  apply mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
  apply sub_nonpos.mpr
  exact (mul_le_mul_of_nonneg_left (le_Cq (distances x) _ hw) (Lm_nonneg m hp)).trans_eq he.symm

theorem majorant_exact (hm : 2 ≤ m) (hn : n = 2*m+1) (x : Fin n → Y)
    (he : total x - perimeter x = Lm m * Cq (distances x))
    (p : Fin n → Plane) (hp : BoundaryOrder p)
    (hs : ∀ i, dist (p i) (p (i+1)) = dist (x i) (x (i+1)))
    (hd : ∀ i j, dist (x i) (x j) ≤ dist (p i) (p j)) :
    distances x = distances p := by
  obtain ⟨k,hk⟩ := max_all m n hm hn p hp
  have h := form_nonpos hm hn x he k
  have hS : perimeter p = perimeter x := sum_congr rfl fun i _ => hs i
  have hR : row x k ≤ row p k := sum_le_sum fun j _ => hd k j
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  rw [score,hS] at hk
  rw [score] at h
  unfold total at hk h
  have hsum : ∑ i, ∑ j, dist (x i) (x j) = ∑ i, ∑ j, dist (p i) (p j) :=
    le_antisymm (sum_le_sum fun i _ => sum_le_sum fun j _ => hd i j)
      (by linarith only [hk,h,mul_le_mul_of_nonneg_left hR (sub_nonneg.mpr hm')])
  have hr := (sum_eq_sum_iff_of_le (s := univ) (fun i _ =>
    sum_le_sum (s := univ) fun j _ => hd i j)).mp hsum
  funext i j
  exact (sum_eq_sum_iff_of_le (fun j _ => hd i j)).mp (hr i (mem_univ i)) j (mem_univ j)

theorem planar_arcs (hm : 2 ≤ m) (hn : n = 2*m+1)
    (p : Fin n → Plane) (hp : BoundaryOrder p) (hc : 0 < Cq (distances p))
    (he : total p - perimeter p = Lm m * Cq (distances p)) : ∃ i, Arcs m p i := by
  obtain ⟨i,hl,_⟩ := balanced_split hm hn p hp (hard hm hn p hc he)
  have hm' : 0 < m := by omega
  have hs := Balanced.Rigid.rigid_split m hm (walk p i) (capPath m p i)
  rw [cap_first, cap_last m hn, block_score m hm' hn, block_score m hm' hn] at hs
  obtain ⟨hf,hq⟩ := hs hl (form_nonpos hm hn p he _) (form_nonpos hm hn p he _)
  have h₀ : ∀ j : ℕ, j < m → p (i+(j:Fin n)) = p i := by
    simpa only [walk, Nat.cast_zero, add_zero] using hf
  rcases hq with hq|hq
  · refine ⟨i,h₀,?_⟩
    simpa only [capPath, walk, Nat.cast_zero, add_zero] using hq
  · let k := i+(m:Fin n)+1
    have hk : k+(m:Fin n) = i := by
      unfold k
      rw [add_right_comm, last_index m hn, sub_add_cancel]
    have ht (j : ℕ) (hj : j < m) : p (k+(j:Fin n)) = p (i-1) := by
      rw [← hq j hj]
      simp only [capPath,walk,Nat.cast_succ,k,add_assoc,add_comm (1:Fin n)]
    refine ⟨k,?_,?_⟩
    · intro j hj
      have h₁ := ht 0 hm'
      rw [Nat.cast_zero,add_zero] at h₁
      exact (ht j hj).trans h₁.symm
    · rw [hk]
      exact h₀

theorem majorized_arcs (hm : 2 ≤ m) (x : Fin (2*m+1) → Y)
    (h : Majorized (distances x)) (hc : 0 < Cq (distances x))
    (he : total x - perimeter x = Lm m * Cq (distances x)) : ∃ i, Arcs m x i := by
  obtain ⟨p,hp,hs,hd⟩ := h
  let y := fun i => point (p i)
  have hy : BoundaryOrder y := boundary hp
  simp only [finRotate_succ_apply] at hs
  have hh := majorant_exact hm rfl x he y hy
    (fun i => (point_dist _ _).trans (hs i)) (fun i j => (hd i j).trans_eq (point_dist _ _).symm)
  change allPairs (distances x) - sides (distances x) = _ at he
  rw [hh] at hc he
  obtain ⟨i,ha,hb⟩ := planar_arcs hm rfl y hy hc he
  have heq (u v : Fin (2*m+1)) (h : y u = y v) : x u = x v := by
    apply dist_eq_zero.mp
    change distances x u v = 0
    rw [hh, distances, h, dist_self]
  exact ⟨i,fun j hj => heq _ _ (ha j hj),fun j hj => heq _ _ (hb j hj)⟩

#print axioms uniform_bound
#print axioms hard_gap
#print axioms majorant_exact
#print axioms majorized_arcs
end OddCycle.Tomar.Rigid
