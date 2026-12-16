import DeepPeak
import SingleCAT0

/-! # CAT(0) strip estimate for a concave 1-Lipschitz depth coordinate -/
open Set CapsetPaper.Geom
noncomputable section
namespace Balanced.Deep

variable {E : Type*} [MetricSpace E]

def ConcaveDepth (T : E → ℝ) : Prop :=
  (∀ p q, |T p-T q| ≤ dist p q) ∧
  ∀ x y, ∀ c : ℝ → E, IsGeodesicPath c x y →
    ∀ t ∈ Icc (0:ℝ) 1, (1-t)*T x+t*T y ≤ T (c (t*dist x y))

theorem cat0_axis (h : IsCAT0 E) (T : E → ℝ) (hT : ConcaveDepth T) : Axis T := by
  refine ⟨hT.1,?_⟩
  intro x y
  obtain ⟨c,hc⟩ := h.1 x y
  refine ⟨fun t => c (t*dist x y),hc.continuousOn_frac,hc.frac_zero,hc.frac_one,?_⟩
  intro t ht
  have h₁ : t * dist x y ∈ Icc (0:ℝ) (dist x y) :=
    ⟨mul_nonneg ht.1 dist_nonneg, mul_le_of_le_one_left dist_nonneg ht.2⟩
  exact ⟨hc.dist_start h₁,(hc.dist_end h₁).trans (by ring),hT.2 _ _ _ hc t ht,
    fun p => cat0_stewart E h x y p c hc t ht⟩

theorem cat0_strip (h : IsCAT0 E) (T : E → ℝ) (hT : ConcaveDepth T)
    (m j : ℕ) (f : ℕ → E) (u v : E) (W ρ : ℝ)
    (hw : 0 ≤ W) (hr : 1/2 ≤ ρ) (hr' : ρ ≤ 1) (hu : T u ≤ 0) (hv : T v ≤ 0)
    (hd : dist u v^2 ≤ (T u-T v)^2+W^2)
    (hf : ∀ i < m, 0 ≤ T (f i) ∧ dist (f i) u^2 ≤ (T (f i)-T u)^2+W^2 ∧
      dist (f i) v^2 ≤ (T (f i)-T v)^2+W^2)
    (hj : j < m) (hz : W+ρ*Real.sqrt (W^2+T (f j)^2) ≤ T (f j)) :
    (2*ρ-1)*partialLength m (m-1) f ≤ lowerSum m f u v ∧
    (2*ρ-1)*partialLength m (m-1) f ≤ energy m f u v := by
  have S : Tube T W ρ u v (f j) :=
    ⟨cat0_axis h T hT,hw,hr,hr',hu,hv,hd,hf j hj,hz⟩
  exact ⟨quantitative_peak m j f u v hj S hf,quantitative_energy m j f u v hj S hf⟩

#print axioms cat0_axis
#print axioms cat0_strip
end Balanced.Deep
