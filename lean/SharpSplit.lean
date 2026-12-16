import SpikePolygon

/-!
# Sharp angular threshold for prescribed splits

Necessity already holds for a four-site polygon. The hypothesis on the
open edges and the repeated vertices is exactly the one used for sufficiency.
-/
open Set
open scoped Fin.NatCast RealInnerProductSpace
noncomputable section
namespace OddCycle.Spike
open Balanced Balanced.Single

theorem failure (m : ℕ) (hm : 2 ≤ m) (θ : ℝ) (hθ : θ ∈ Icc (0:ℝ) Real.pi)
    (h : Real.cos θ < threshold m) :
    ∃ p : Fin (2*m+1) → Plane, BoundaryOrder p ∧ Valid m θ p 0 ∧ splitEnergy m p 0 < 0 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  have hn : 0 < n := by omega
  let c := max (Real.cos θ) 0
  have ht := threshold_bounds (n+1) hm
  have hc : 0 ≤ c := le_max_right _ _
  have hc' : c < threshold (n+1) := max_lt h ht.1
  have hc₁ : c < 1 := by linarith only [hc',ht.2]
  obtain ⟨hp,hq,hd⟩ := units c hc hc₁.le
  obtain ⟨_,hb,hk,_⟩ := params n hn
  let R := ‖direction first (second c) (alpha n) (gamma n)‖
  have hr : cost n < R := by
    have he := necessary _ hm c hc'
    dsimp only at he
    rw [Nat.cast_succ,add_sub_cancel_right] at he
    apply (sq_lt_sq₀ hk.le (norm_nonneg _)).mp
    rw [direction_sq _ _ _ _ hp hq,hd]
    exact he
  have hR := hk.trans hr
  let s := (R-cost n)/(gamma n*R)
  have hs : 0 < s := div_pos (sub_pos.mpr hr) (mul_pos hb hR)
  have he : s*(gamma n*R)=R-cost n := div_mul_cancel₀ _ (mul_pos hb hR).ne'
  have hs' : gamma n*s*R < 2*(R-cost n) := by linarith only [he,hr]
  exact ⟨examplePolygon n first (second c) s,
    counter n hn first (second c) s θ hp hq (hc.trans_eq hd.symm)
      (hd.trans_lt hc₁) hθ ((le_max_left _ _).trans_eq hd.symm) hs hs'⟩

theorem sharp (m : ℕ) (hm : 2 ≤ m) (θ : ℝ) (hθ : θ ∈ Icc (0:ℝ) Real.pi) :
    Universal m θ ↔ threshold m ≤ Real.cos θ := by
  constructor
  · intro h
    by_contra! small
    obtain ⟨p,hp,hv,he⟩ := failure m hm θ hθ small
    exact he.not_ge (h p hp 0 hv)
  · intro hc p _ i hi
    exact angular_energy m _ _ _ θ hm hθ.2 hc hi

/-- Expanded cyclic statement, with the optimal cosine expressed explicitly. -/
theorem sharp_prescribed_split (m : ℕ) (hm : 2 ≤ m) (θ : ℝ)
    (h₀ : 0 ≤ θ) (hπ : θ ≤ Real.pi) :
    (∀ p : Fin (2*m+1) → Plane, BoundaryOrder p → ∀ i : Fin (2*m+1),
      (∀ k ∈ Finset.range (m-1),
        let x := walk p i k
        let y := walk p i (k+1)
        let u := p (i+(m:Fin (2*m+1)))
        let v := p (i-1)
        ∀ t ∈ Ioo (0:ℝ) 1, onEdge x y t ≠ u → onEdge x y t ≠ v →
          InnerProductGeometry.angle (onEdge x y t-u) (onEdge x y t-v) ≤ θ) →
      0 ≤ energy m (walk p i) (p (i+(m:Fin (2*m+1)))) (p (i-1))) ↔
    1 - (2*(m:ℝ)^2+((m:ℝ)-1)) /
      (2*((1+beta m)*(m:ℝ)^2+(beta m)^2*((m:ℝ)-1))) ≤ Real.cos θ :=
  sharp m hm θ ⟨h₀,hπ⟩

#print axioms failure
#print axioms sharp
#print axioms sharp_prescribed_split
end OddCycle.Spike
