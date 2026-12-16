import SingleGain
import CapsetPaper.Metric.Proof.CAT0Basic

/-!
# The one-point certificate in CAT(0) spaces

The interpolation property used by the radial proof agrees with the
geodesic and midpoint definition in the ported library.
-/
open CapsetPaper.Geom Set
noncomputable section
namespace Balanced.Single

variable {E : Type*} [MetricSpace E]

theorem of_cat0 (h : IsCAT0 E) : Comparison E := by
  intro a b t ht
  obtain ⟨c,hc⟩ := h.1 a b
  have ht' : t * dist a b ∈ Icc (0:ℝ) (dist a b) :=
    ⟨mul_nonneg ht.1 dist_nonneg, mul_le_of_le_one_left dist_nonneg ht.2⟩
  exact ⟨c (t*dist a b), hc.dist_start ht', (hc.dist_end ht').trans (by ring),
    fun p => cat0_stewart E h a b p c hc t ht⟩

theorem Comparison.geodesic (h : Comparison E) : IsGeodesicSpace E := by
  intro a b
  by_cases he : a=b
  · subst b
    refine ⟨fun _ => a,rfl,rfl,?_⟩
    intro s hs t ht
    rw [dist_self, Icc_self] at hs ht
    rw [mem_singleton_iff] at hs ht
    rw [hs,ht,sub_self,abs_zero,dist_self]
  have hp := dist_pos.mpr he
  let P := fun (t : ℝ) (w : E) => t ∈ Icc (0:ℝ) 1 →
    dist a w = t*dist a b ∧ dist w b = (1-t)*dist a b ∧
    ∀ p, dist p w ^ 2 ≤ (1-t)*dist p a ^ 2 + t*dist p b ^ 2 - t*(1-t)*dist a b ^ 2
  have hex (t : ℝ) : ∃ w, P t w := by
    by_cases ht : t ∈ Icc (0:ℝ) 1
    · obtain ⟨w,hw⟩ := h a b t ht
      exact ⟨w,fun _ => hw⟩
    · exact ⟨a,fun hh => (ht hh).elim⟩
  let c := fun t => Classical.choose (hex t)
  have hc (t : ℝ) : P t (c t) := Classical.choose_spec (hex t)
  have hd (s t : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
      dist (c s) (c t) = |s-t| * dist a b := by
    have h₁ := (hc t ht).2.2 (c s)
    rw [dist_comm (c s) a,(hc s hs).1,(hc s hs).2.1] at h₁
    refine le_antisymm ?_ ?_
    · apply (sq_le_sq₀ dist_nonneg (by positivity : 0 ≤ |s-t| * dist a b)).mp
      rw [mul_pow, sq_abs]
      linarith only [h₁]
    · have h₂ := abs_dist_sub_le (c s) (c t) a
      rw [dist_comm (c s) a,dist_comm (c t) a,(hc s hs).1,(hc t ht).1,
        ← sub_mul,abs_mul,abs_of_pos hp] at h₂
      exact h₂
  have hi (t : ℝ) (ht : t ∈ Icc (0:ℝ) (dist a b)) : t / dist a b ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg ht.1 hp.le,(div_le_one hp).mpr ht.2⟩
  refine ⟨fun t => c (t/dist a b),?_,?_,?_⟩
  · simp only [zero_div]
    exact (dist_eq_zero.mp ((hc 0 ⟨le_rfl,zero_le_one⟩).1.trans (zero_mul _))).symm
  · simp only [div_self hp.ne']
    exact dist_eq_zero.mp ((hc 1 ⟨zero_le_one,le_rfl⟩).2.1.trans (by ring))
  · intro s hs t ht
    rw [hd _ _ (hi s hs) (hi t ht), ← sub_div, abs_div, abs_of_pos hp, div_mul_cancel₀ _ hp.ne']

theorem Comparison.cat0 (h : Comparison E) : IsCAT0 E := by
  refine ⟨h.geodesic,?_⟩
  intro x y z m hm
  obtain ⟨w,_,_,hw⟩ := h y z (1/2) (by constructor <;> norm_num)
  have h₁ := hw m
  rw [dist_comm m y,hm.1,hm.2] at h₁
  have he : m = w := dist_eq_zero.mp (by nlinarith only [h₁,dist_nonneg (x:=m) (y:=w)])
  rw [he]
  linarith only [hw x]

theorem comparison_iff : Comparison E ↔ IsCAT0 E := ⟨Comparison.cat0, of_cat0⟩

theorem cat0_test (hE : IsCAT0 E) {m : ℕ} {f : ℕ → E} {u v : E}
    (hm : 2 ≤ m) (h : Certificate m f u v) :
    0 ≤ lowerSum m f u v ∧ 0 ≤ energy m f u v :=
  ⟨h.lower (of_cat0 hE) hm,h.energy_nonneg (of_cat0 hE) hm⟩

#print axioms comparison_iff
#print axioms cat0_test
end Balanced.Single
