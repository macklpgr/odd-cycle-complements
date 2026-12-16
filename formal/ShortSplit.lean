import RadialDepth
import PeakSplit
import TwoPeak

/-!
# The median projection supplies the support conditions

Use the same block choice for all sizes. For the small sizes retain the
identity of the selected extreme point so that its height is available.
-/
open Finset Balanced
open scoped Fin.NatCast
noncomputable section
namespace OddCycle
variable {n m : ℕ} [NeZero n] {p : Fin n → Plane} (F : Frame p)

theorem Frame.choose_peak (hp : BoundaryOrder p) (hn : n = 2*m+1) (k : ℝ)
    (hk : k * span (fun i => F.Y (p i)) ≤ span (fun i => F.X (p i)) / 2) :
    ∃ (i : Fin n) (j : ℕ) (ε c : ℝ),
      let X := ε • F.X
      let y := fun i => F.Y (p i)
      ε^2 = 1 ∧
      PeakData m j (walk p i) (p (i+(m:Fin n))) (p (i-1)) X F.Y c (value y 0) (span y) k ∧
      c < X (walk p i j) ∧
      (∀ a, X (p a) ≤ X (walk p i j)) ∧
      span (fun a => F.X (p a)) / 2 ≤ X (walk p i j) - c := by
  let x := fun i => F.X (p i)
  let y := fun i => F.Y (p i)
  obtain ⟨ε,c,z,hε,h₁,h₂,hz,hX⟩ := signed_median x hn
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
  obtain ⟨i,ht,hw⟩ := Median.median_window (m:=m) p hp X c h₁ h₂ ⟨z,hd⟩
  have hidx := Median.index_recover i z
  refine ⟨i,(z-i).val,ε,c,hε,?_,?_,?_,?_⟩
  · apply Median.at_index hn p X F.Y hc c (value y 0) (span y) k (span_nonneg y)
      hv i _ (ht z hd) _ ht hw
    rw [hidx]
    exact hk.trans hX
  · rw [walk,hidx]
    exact hd
  · rw [walk,hidx]
    exact hz
  · rw [walk,hidx]
    exact hX

theorem split_two (hn : n = 2*2+1) (hp : BoundaryOrder p) (hh : Hard 2 p) :
    ∃ i, 0 ≤ splitTest 2 p i ∧ 0 ≤ splitEnergy 2 p i := by
  obtain ⟨G⟩ := frame_exists p (hard_pos hn (by decide) p hh)
  obtain ⟨i,j,ε,c,_,data,hc,_,_⟩ := G.choose_peak hp hn _ (G.two_depth hp hn hh)
  have ht : 0 ≤ splitTest 2 p i := two_peak j _ _ _ _ _ _ _ _ data hc
  exact ⟨i,ht,ht.trans (lowerSum_le_energy 2 _ _ _)⟩

theorem split_short (cert : SmallPeakTheorem Plane)
    (hm : 3 ≤ m) (hm' : m ≤ 7) (hn : n = 2*m+1) (hp : BoundaryOrder p) (hh : Hard m p) :
    ∃ i, 0 ≤ splitTest m p i ∧ 0 ≤ splitEnergy m p i := by
  obtain ⟨G⟩ := frame_exists p (hard_pos hn (by omega) p hh)
  obtain ⟨⟨hr,hr',he⟩,H,b,hη,hb,hb',hk,hv⟩ := short_bounds hn hm hm' G.axes.hi
    (G.determinant hn (by omega) hh)
  have hdepth := G.short_depth hp _ _ _ hη hb hb' hk hv
  obtain ⟨i,j,ε,c,hε,data,hc,hz,hX⟩ := G.choose_peak hp hn _ hdepth
  have hrad := G.radial hp hε (i+(j:Fin n)) hz hr hr' he _ hX
  have ht : 0 ≤ splitTest m p i :=
    cert m j _ _ _ _ _ _ _ _ hm hm' data hc (fun _ _ => hz _) hrad
  exact ⟨i,ht,ht.trans (lowerSum_le_energy m _ _ _)⟩

theorem combine (cert : SmallPeakTheorem Plane) : SplitFrom 2 := by
  intro m n inst hm hn p hp hh
  rcases (show m = 2 ∨ (3 ≤ m ∧ m ≤ 6) ∨ 7 ≤ m by omega) with h|h|h
  · subst m
    exact split_two hn hp hh
  · exact split_short cert h.1 (by omega) hn hp hh
  · exact split_seven m n h hn p hp hh

#print axioms Frame.choose_peak
#print axioms split_two
#print axioms split_short
#print axioms combine
end OddCycle
