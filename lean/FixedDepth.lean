import FixedFailure

/-!
# Exact strip depth for each fixed size

At m = 2 the extremal peak lies inside the strip. At every larger size
an extremal peak can be taken on its upper side.
-/
open scoped Fin.NatCast
noncomputable section
namespace OddCycle.Depth
open Balanced Balanced.Fixed

def AtSize (m : ℕ) (K : ℝ) (F : ℕ → (ℕ → Plane) → Plane → Plane → ℝ) : Prop :=
  ∀ p : Fin (2*m+1) → Plane, BoundaryOrder p →
    ∀ (i : Fin (2*m+1)) (j : ℕ) (X Y : Plane →ₗ[ℝ] ℝ) (c d W : ℝ),
      PeakData m j (walk p i) (p (i+(m:Fin (2*m+1)))) (p (i-1)) X Y c d W K →
      0 ≤ F m (walk p i) (p (i+(m:Fin (2*m+1)))) (p (i-1))

theorem fixed_depth {m : ℕ} (hm : 2 ≤ m) {K : ℝ} (hk : 0 ≤ K) :
    (AtSize m K lowerSum ↔ cutoff m ≤ K) ∧ (AtSize m K energy ↔ cutoff m ≤ K) := by
  have h₀ : cutoff m ≤ K → AtSize m K lowerSum :=
    fun h _ _ _ _ _ _ _ _ _ hp => strongest hm h hp
  have h₁ : AtSize m K lowerSum → AtSize m K energy :=
    fun h p hp i j X Y c d W data =>
      (h p hp i j X Y c d W data).trans (lowerSum_le_energy _ _ _ _)
  have h₂ : AtSize m K energy → cutoff m ≤ K := by
    intro h
    by_contra! hf
    obtain ⟨p,hp,hd,he⟩ := fixed_failure hm hk hf
    exact he.not_ge (h p hp 0 0 X Y 0 0 1 hd)
  exact ⟨⟨h₂ ∘ h₁,h₀⟩,⟨h₂,h₁ ∘ h₀⟩⟩

theorem pentagon_iff {K : ℝ} (hk : 0 ≤ K) :
    AtSize 2 K energy ↔
      Real.sqrt (1-((1+Real.sqrt 201)/100)^2)/(1+2*((1+Real.sqrt 201)/100)) ≤ K := by
  have he := (fixed_depth (le_refl 2) hk).2
  rw [cutoff,if_pos rfl] at he
  exact he

theorem many_iff {m : ℕ} (hm : 3 ≤ m) {K : ℝ} (hk : 0 ≤ K) :
    AtSize m K energy ↔
      1+(((m:ℝ)^2-3*m+1)/(2*(m:ℝ)^2-2*m+1))*Real.sqrt (K^2+1) ≤ K :=
  (fixed_depth (by omega : 2 ≤ m) hk).2.trans (cutoff_iff hm)

#print axioms fixed_depth
#print axioms pentagon_iff
#print axioms many_iff
end OddCycle.Depth
