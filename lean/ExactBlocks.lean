import ArcRotation

/-!
# Exact stability at every deficit for three consecutive constant blocks

The maximum possible error after the best cyclic shift is the displayed
max-min formula. The upper bound holds for all metric spaces. A normalized
Euclidean list attains it, including at both coincident-site endpoints.
-/

noncomputable section
namespace OddCycle.Stability
open OddCycle.Tomar OddCycle.Tomar.Rigid CapsetPaper.Geom
open scoped Fin.NatCast
universe u

def profile (m : ℕ) (t : ℝ) : ℝ :=
  max (min (short m 1) (modulus m t))
      (min (long m 1) (2*base m*step m t + step m t ^ 2))

variable {m : ℕ} {t s : ℝ}

theorem modulus_change (hm : 2 ≤ m) : modulus m (changeover m) = short m 1 := by
  rw [changeover, parametrization hm (ν_pos m).le]
  unfold short ν μ
  field_simp
  ring

theorem modulus_mono (hm : 2 ≤ m) (h : s ≤ t) : modulus m s ≤ modulus m t := by
  have h1 : (1:ℝ) < m := by exact_mod_cast hm
  have hp := sub_pos.mpr h1
  exact add_le_add (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h (by positivity)))
    (div_le_div_of_nonneg_right h hp.le)

theorem modulus_step (hm : 2 ≤ m) (ht : 0 ≤ t) :
    modulus m t = ((m:ℝ)+1)*(step m t + step m t^2) := by
  have hp := square_pos hm
  have h1 : (1:ℝ) < m := by exact_mod_cast hm
  have h2 := sub_pos.mpr h1
  have eq : (m:ℝ)^2-1 = ((m:ℝ)+1)*(m-1:ℝ) := by ring
  unfold modulus step
  rw [mul_add]
  congr 1
  · apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),eq]
    field_simp
  · rw [Real.sq_sqrt (by positivity),eq]
    field_simp

theorem radius_eq (m : ℕ) (t : ℝ) :
    radius m t ^ 2 - base m^2 =
      min (long m 1) (2*base m*step m t + step m t ^ 2) := by
  have hu := (base_bounds m).1
  have hs : 0 ≤ step m t := Real.sqrt_nonneg _
  rw [long_eq,radius]
  rcases le_total 1 (base m + step m t) with h|h
  · rw [min_eq_left h,one_pow,min_eq_left]
    nlinarith only [h]
  · rw [min_eq_right h,min_eq_right]
    · ring
    · nlinarith only [h,hu,hs]

theorem envelope_eq (hm : 2 ≤ m) (ht : 0 ≤ t) : envelope m t = profile m t := by
  rw [profile,← radius_eq,envelope]
  split
  · rename_i hb
    have h := (modulus_mono hm hb.le).trans_eq (modulus_change hm)
    rw [min_eq_right h, max_eq_left]
    rw [radius_eq]
    apply le_trans (min_le_right _ _)
    rw [modulus_step hm ht]
    have h1 : (1:ℝ) < m := by exact_mod_cast hm
    have hs : 0 ≤ step m t := Real.sqrt_nonneg _
    have hb' : 2*base m ≤ (m:ℝ)+1 := by linarith only [(base_bounds m).2,h1]
    linarith only [mul_le_mul_of_nonneg_right hb' hs,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sq_nonneg (step m t))]
  · rename_i h
    rw [min_eq_left ((modulus_change hm).symm.le.trans (modulus_mono hm (le_of_not_gt h)))]

/-- Upper bound after a cyclic shift, and an example on which every
cyclic shift requires that much error. -/
theorem exact_blocks (hm : 2 ≤ m) (ht : 0 ≤ t) :
    (∀ (Y : Type u) [MetricSpace Y] (x : Fin (2*m+1) → Y),
      (∃ i, Arcs m x i) → Cq (distances x) = 1 →
      Lm m - t ≤ edgeSum (cycleCompl (2*m+1)) (distances x) →
      ∃ j, Fits m x j (profile m t)) ∧
    IsCAT0 Plane ∧
    ∃ x : Fin (2*m+1) → Plane, Arcs m x 0 ∧ Cq (distances x) = 1 ∧
      Lm m - t ≤ edgeSum (cycleCompl (2*m+1)) (distances x) ∧
      Fits m x 0 (profile m t) ∧
      ∀ j e, Fits m x j e → profile m t ≤ e := by
  rw [← envelope_eq hm ht]
  constructor
  · rintro Y hY x ⟨i,hi⟩ hc he
    exact ⟨i,fun s q => (fits_aligned hi s q).trans (profile_upper hm ht x i hi hc he)⟩
  · obtain ⟨h,x,hx,hc,he,eq⟩ := profile_attained hm ht
    rw [← eq]
    exact ⟨h,x,hx,hc,he,fits_aligned hx,fun _ _ hf => aligned_minimal hm hx hc hf⟩

#print axioms exact_blocks
end OddCycle.Stability
