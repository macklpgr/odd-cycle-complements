import PeakNumbers
import MedianStrip
import Peak
import CyclicMass

/-!
# A balanced split for every odd size from fifteen onward

The eigenframe construction uses no convexity. The boundary hypothesis is
needed for the range of a projection and for the existence of a median block.
-/
open Finset
open scoped Fin.NatCast
noncomputable section
namespace OddCycle
variable {m n : ℕ} [NeZero n] {p : Fin n → Plane} (F : Frame p)

/-- The two possible signs of the principal coordinate. -/
theorem signed_median (v : Fin n → ℝ) (hn : n = 2*m+1) :
    ∃ ε c : ℝ, ∃ z : Fin n, ε^2 = 1 ∧
      (univ.filter (fun i => c < ε * v i)).card ≤ m ∧
      m ≤ (univ.filter (fun i => c ≤ ε * v i)).card ∧
      (∀ i, ε*v i ≤ ε*v z) ∧ span v / 2 ≤ ε * v z - c := by
  have hm : m < n := by omega
  rcases le_total (span v / 2) (value v (n-1) - value v m) with h|h
  · refine ⟨1,value v m,Tuple.sort v ((n-1:ℕ):Fin n),by norm_num,?_,?_,?_,?_⟩
    · simp only [one_mul]
      exact (value_gt_count v hm).trans (by omega)
    · simp only [one_mul]
      exact le_trans (show m ≤ n-m by omega) (value_ge_count v hm)
    · simp only [one_mul]
      exact fun i => (value_bounds v i).2
    · rw [one_mul]
      exact h
  · refine ⟨-1,-value v m,Tuple.sort v (0:Fin n),by norm_num,?_,?_,?_,?_⟩
    · simpa only [neg_one_mul,neg_lt_neg_iff] using
        (show (univ.filter (fun i => v i < value v m)).card ≤ m from value_lt_count v hm)
    · simp only [neg_one_mul,neg_le_neg_iff]
      exact (Nat.le_succ m).trans (value_le_count v hm)
    · simp only [neg_one_mul,neg_le_neg_iff]
      exact fun i => (value_bounds v i).1
    · rw [neg_one_mul]
      change span v / 2 ≤ -value v 0 - -value v m
      unfold span at *
      linarith only [h]

theorem Frame.peak (hp : BoundaryOrder p) (hn : n = 2*m+1) (hm : 2 ≤ m) (k : ℝ)
    (hk : k * span (fun i => F.Y (p i)) ≤ span (fun i => F.X (p i)) / 2) :
    ∃ (i : Fin n) (j : ℕ) (X : Coord) (c d W : ℝ),
      Balanced.PeakData m j (walk p i) (p (i+(m:Fin n))) (p (i-1)) X F.Y c d W k := by
  let x := fun i => F.X (p i)
  let y := fun i => F.Y (p i)
  obtain ⟨ε,c,z,hε,h₁,h₂,_,hX⟩ := signed_median x hn
  let X : Coord := ε • F.X
  have hc (q : Plane) : ‖q‖^2 = (X q)^2 + (F.Y q)^2 := by
    dsimp only [X,LinearMap.smul_apply,smul_eq_mul]
    rw [mul_pow,hε,one_mul,F.coords]
  have hv (i : Fin n) : F.Y (p i) ∈ Set.Icc (value y 0) (value y 0 + span y) := by
    rw [span,add_sub_cancel]
    exact value_bounds y i
  have hd : c < X (p z) := by
    change c < ε*x z
    have ht : 0 < span x := F.span_pos hp
    linarith only [hX,ht]
  obtain ⟨i,j,data⟩ := median_peak hn hm p hp X F.Y hc c (value y 0) (span y) k (X (p z))
    (span_nonneg y) hv h₁ h₂ hd ⟨z,le_rfl⟩ (hk.trans hX)
  exact ⟨i,j,X,c,_,_,data⟩

theorem split_seven : SplitFrom 7 := by
  intro m n inst hm hn p hp hh
  have hm' : 2 ≤ m := by omega
  obtain ⟨F⟩ := frame_exists p (hard_pos hn hm' p hh)
  obtain ⟨k,r,ρ,hb,hρ,hk⟩ := F.peak_numbers hp hn hm hh
  obtain ⟨i,j,X,c,d,W,data⟩ := F.peak hp hn hm' k hk
  have ht : 0 ≤ splitTest m p i := Balanced.peak_theorem (E := Plane) m j _ _ _ X F.Y
    c d W k r ρ hm' data hb hρ
  exact ⟨i,ht,ht.trans (Balanced.lowerSum_le_energy m _ _ _)⟩

theorem max_seven : MaxFrom 7 := split_to_max (by decide) split_seven

theorem mass_seven : MassFrom 7 := max_to_mass (by decide) max_seven

#print axioms signed_median
#print axioms Frame.peak
#print axioms split_seven
#print axioms max_seven
#print axioms mass_seven
end OddCycle
