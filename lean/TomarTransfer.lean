import PolygonTurn
import OddComplements

/-!
# Transfer to a distance matrix with a planar majorant

The proof of the witness identity only needs a symmetric matrix with zero
diagonal. The comparison of scores needs just equality on sides and entrywise
domination. No metric or curvature assumption is required for the transfer.
-/
open Finset
open scoped Fin.NatCast
noncomputable section
namespace OddCycle.Tomar

def probVec (V : Type) [Fintype V] : Set (V → ℝ) :=
  {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}

def Cq {V : Type} [Fintype V] (d : V → V → ℝ) : ℝ :=
  2 * sSup ((fun w : V → ℝ => ∑ i, ∑ j, w i * w j * d i j) '' probVec V)

def Lm (m : ℕ) : ℝ := ((m:ℝ)-1)*(2*(m:ℝ)+3)^2 / (4*((m:ℝ)+1))

theorem le_Cq {V : Type} [Fintype V] (d : V → V → ℝ) (w : V → ℝ) (hw : w ∈ probVec V) :
    2 * ∑ i, ∑ j, w i * w j * d i j ≤ Cq d := by
  classical
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
  refine le_csSup ?_ (Set.mem_image_of_mem _ hw)
  refine ⟨∑ i, ∑ j, |d i j|,?_⟩
  rintro _ ⟨u,hu,rfl⟩
  have hu' (i : V) : u i ≤ 1 :=
    (single_le_sum (fun j _ => hu.1 j) (mem_univ i)).trans_eq hu.2
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have hb := mul_le_mul (hu' i) (hu' j) (hu.1 j) zero_le_one
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg (hu.1 i) (hu.1 j))).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hb (abs_nonneg (d i j)))

theorem Lm_nonneg (m : ℕ) (hm : 1 ≤ m) : 0 ≤ Lm m := by
  have h : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr h) (sq_nonneg _)) (by positivity)

variable {N m n : ℕ}

/-- Tomar's vertex form of polygonal majorisation at a fixed matrix. -/
def Majorized (d : Fin (N+1) → Fin (N+1) → ℝ) : Prop :=
  ∃ p : Fin (N+1) → ℝ × ℝ, IsConvexPolygon p ∧
    (∀ i, eucl (p i) (p (finRotate (N+1) i)) = d i (finRotate (N+1) i)) ∧
    ∀ i j, d i j ≤ eucl (p i) (p j)

def allPairs (d : Fin n → Fin n → ℝ) : ℝ := (∑ i, ∑ j, d i j)/2

def sides [NeZero n] (d : Fin n → Fin n → ℝ) : ℝ := ∑ i, d i (i+1)

def form [NeZero n] (m : ℕ) (d : Fin n → Fin n → ℝ) (k : Fin n) : ℝ :=
  (m:ℝ)^2 * sides d - allPairs d - ((m:ℝ)-1) * ∑ j, d k j

theorem planar_form (hm : 2 ≤ m) (p : Fin (2*m+1) → ℝ × ℝ) (hp : IsConvexPolygon p) :
    ∃ k, 0 ≤ form m (fun i j => eucl (p i) (p j)) k := by
  obtain ⟨k,hk⟩ := max_all m (2*m+1) hm rfl _ (boundary hp)
  unfold score perimeter length total row at hk
  simp only [point_dist] at hk
  exact ⟨k,hk⟩

theorem compare_form [NeZero n] (hm : 1 ≤ m) (d e : Fin n → Fin n → ℝ)
    (hs : ∀ i, e i (i+1) = d i (i+1)) (hd : ∀ i j, d i j ≤ e i j) (k : Fin n) :
    form m e k ≤ form m d k := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h₁ : sides e = sides d := sum_congr rfl (fun i _ => hs i)
  have h₂ : allPairs d ≤ allPairs e := div_le_div_of_nonneg_right
    (sum_le_sum fun i _ => sum_le_sum fun j _ => hd i j) (by norm_num)
  have h₃ : ∑ j, d k j ≤ ∑ j, e k j := sum_le_sum fun j _ => hd k j
  rw [form,form,h₁]
  exact sub_le_sub (sub_le_sub le_rfl h₂)
    (mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr hm'))

theorem majorized_form (hm : 2 ≤ m) (d : Fin (2*m+1) → Fin (2*m+1) → ℝ)
    (h : Majorized d) : ∃ k, 0 ≤ form m d k := by
  obtain ⟨p,hp,hs,hd⟩ := h
  obtain ⟨k,hk⟩ := planar_form hm p hp
  simp only [finRotate_succ_apply] at hs
  exact ⟨k,hk.trans (compare_form (by omega) _ _ hs hd k)⟩

/-- Exact weight identity. Triangle inequalities are not involved. -/
theorem quadratic_matrix (hm : 1 ≤ m) (d : Fin n → Fin n → ℝ)
    (hs : ∀ i j, d i j = d j i) (hd : ∀ i, d i i = 0) (k : Fin n) :
    (∑ i, ∑ j, Transport.witness m k i * Transport.witness m k j * d i j) =
      (((m:ℝ)+1)^2*(2*allPairs d)-2*((m:ℝ)+1)*∑ j, d k j) /
        ((m:ℝ)*(2*(m:ℝ)+3))^2 := by
  let g := fun i => ∑ j, Transport.witness m k j * d i j
  have ho : (∑ i, ∑ j, Transport.witness m k i * Transport.witness m k j * d i j) =
      ∑ i, Transport.witness m k i * g i := by
    simp only [g,mul_sum,mul_assoc]
  have hi : ∀ i, g i = (((m:ℝ)+1)*∑ j, d i j - d i k) / ((m:ℝ)*(2*(m:ℝ)+3)) :=
    fun i => Transport.witness_linear m k (d i)
  have hr : ∑ i, d i k = ∑ i, d k i := sum_congr rfl fun _ _ => hs _ _
  rw [ho,Transport.witness_linear]
  simp only [hi,← sum_div,sum_sub_distrib,← mul_sum,hr,hd,allPairs]
  have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m from hm)
  field_simp
  ring

theorem matrix_identity [NeZero n] (hm : 1 ≤ m) (d : Fin n → Fin n → ℝ)
    (hs : ∀ i j, d i j = d j i) (hd : ∀ i, d i i = 0) (k : Fin n) :
    (m:ℝ)^2 * (Lm m * (2*∑ i, ∑ j,
      Transport.witness m k i * Transport.witness m k j * d i j) -
      (allPairs d-sides d)) = form m d k := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m from hm)
  rw [quadratic_matrix hm d hs hd,Lm,form]
  field_simp
  ring

theorem majorized_witness (hm : 2 ≤ m) (d : Fin (2*m+1) → Fin (2*m+1) → ℝ)
    (hs : ∀ i j, d i j = d j i) (hd : ∀ i, d i i = 0) (h : Majorized d) :
    ∃ k, Transport.witness m k ∈ probVec (Fin (2*m+1)) ∧
      allPairs d - sides d ≤ Lm m *
        (2 * ∑ i, ∑ j, Transport.witness m k i * Transport.witness m k j * d i j) := by
  obtain ⟨k,hk⟩ := majorized_form hm d h
  have hm' : 0 < m := by omega
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm'
  refine ⟨k,⟨Transport.witness_nonneg m hm' k,Transport.witness_normalized m hm' rfl k⟩,?_⟩
  apply sub_nonneg.mp
  apply le_of_mul_le_mul_left _ (pow_pos hp 2)
  rw [mul_zero,matrix_identity hm' d hs hd]
  exact hk

theorem majorized_bound (hm : 2 ≤ m) (d : Fin (2*m+1) → Fin (2*m+1) → ℝ)
    (hs : ∀ i j, d i j = d j i) (hd : ∀ i, d i i = 0) (h : Majorized d) :
    allPairs d - sides d ≤ Lm m * Cq d := by
  obtain ⟨k,hw,ht⟩ := majorized_witness hm d hs hd h
  exact ht.trans (mul_le_mul_of_nonneg_left (le_Cq d _ hw) (Lm_nonneg _ (by omega)))

#print axioms planar_form
#print axioms majorized_form
#print axioms matrix_identity
#print axioms majorized_witness
#print axioms majorized_bound
end OddCycle.Tomar
