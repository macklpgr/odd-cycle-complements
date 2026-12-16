import StripChain
import Sixty

/-!
# Finite balanced score from a projection split

Each half is oriented from its outer end towards either central vertex.
The two endpoint roles interchange on reversal.
-/
open Finset
noncomputable section
namespace Balanced

section Metric
variable {X : Type*} [PseudoMetricSpace X]

theorem edgeGain_reverse (p q u v : X) (a b β : ℝ) :
    edgeGain q p v u b a β = edgeGain p q u v a b β := by
  dsimp only [edgeGain]
  rw [dist_comm q p,
    show (dist p v-dist q v)-(dist p u-dist q u) =
      (dist q u-dist p u)-(dist q v-dist p v) by ring]
  ring

theorem gain_flip (m i : ℕ) (hi : i < m-1) (f : ℕ → X) (u v : X) :
    gain m i v u (flipPath (m-1) f i) (flipPath (m-1) f (i+1)) =
      gain m (m-1-1-i) u v (f (m-1-1-i)) (f (m-1-1-i+1)) := by
  have h₁ : ((m-1-1-i:ℕ):ℝ)+1 = (m:ℝ)-(i+1) := by
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one]
    ring
  have h₂ : (m:ℝ)-(((m-1-1-i:ℕ):ℝ)+1) = i+1 := by linarith only [h₁]
  unfold gain flipPath
  rw [show m-1-i = m-1-1-i+1 by omega,show m-1-(i+1) = m-1-1-i by omega, h₂,h₁]
  exact edgeGain_reverse _ _ _ _ _ _ _

theorem lower_halves (m j : ℕ) (hj : j < m) (f : ℕ → X) (u v : X) :
    lowerSum m f u v =
      halfGain m j f u v + halfGain m (m-1-j) (flipPath (m-1) f) v u := by
  let G := fun i => gain m i u v (f i) (f (i+1))
  have hs := sum_range_add G j (m-1-j)
  rw [Nat.add_sub_of_le (show j ≤ m-1 by omega)] at hs
  change (∑ i ∈ range (m-1), G i) = _
  rw [hs]
  unfold halfGain
  congr 1
  rw [← sum_range_reflect (fun i => G (j+i)) (m-1-j)]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  rw [gain_flip m i (by omega), show j+(m-1-j-1-i) = m-1-1-i by omega]

end Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Strip criterion. It also applies to nonconvex and degenerate paths. -/
theorem strip_theorem : StripTheorem E := by
  intro m j f u v X Y c d W K r ρ hm data h
  obtain ⟨hj',hj⟩ := data.middle
  have hjm : j < m := by omega
  have hk : 2*(m-1-j) ≤ m := by omega
  have he : flipPath (m-1) f (m-1-j) = f j := by
    rw [flipPath,show m-1-(m-1-j) = j by omega]
  let S : Strip m u v (f j) :=
    ⟨X,Y,c,d,W,K,r,ρ,data.coords,h,data.width,data.capU,data.capV,
      data.vertU,data.vertV,data.farY j hjm,data.deep⟩
  let T : Strip m v u (flipPath (m-1) f (m-1-j)) :=
    ⟨X,Y,c,d,W,K,r,ρ,data.coords,h,data.width,data.capV,data.capU,
      data.vertV,data.vertU,by rw [he]; exact data.farY j hjm,by rw [he]; exact data.deep⟩
  rw [lower_halves m j hjm]
  apply add_nonneg
  · apply half_nonneg f S hm hj
    intro i hi
    exact ⟨data.farX i (by omega),data.farY i (by omega)⟩
  · apply half_nonneg _ T hm hk
    intro i _
    exact ⟨data.farX (m-1-i) (by omega),data.farY (m-1-i) (by omega)⟩

theorem strip_score (m j : ℕ) (f q : ℕ → E) (X Y : E →ₗ[ℝ] ℝ) (c d W K r ρ : ℝ)
    (hm : 2 ≤ m) (data : StripData m j f (q 0) (q m) X Y c d W K)
    (h : StripBounds m K r ρ) :
    0 ≤ lowerSum m f (q 0) (q m) ∧ 0 ≤ energy m f (q 0) (q m) ∧
    0 ≤ max (score m f q (q 0)) (score m f q (q m)) := by
  have h₀ := strip_theorem (E := E) m j f _ _ X Y c d W K r ρ hm data h
  exact ⟨h₀,finite_test m f q hm h₀⟩

#print axioms lower_halves
#print axioms strip_theorem
#print axioms strip_score
end Balanced
