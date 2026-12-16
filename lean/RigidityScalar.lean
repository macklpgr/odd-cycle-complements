import RigidityData

/-!
# Three-site extremal distances and exact probability deficit

Only two scalar variations are needed. A positive first variation would
increase the objective at an explicit point of the probability simplex.
-/
noncomputable section
namespace OddCycle.Tomar.Rigid

theorem μν_sum (m : ℕ) : 2*μ m + ν m = 1 := by
  unfold μ ν
  field_simp
  ring

theorem ν_pos (m : ℕ) : 0 < ν m := by unfold ν; positivity

theorem ν_le_μ (m : ℕ) : ν m ≤ μ m :=
  div_le_div_of_nonneg_right (by linarith only [Nat.cast_nonneg (α := ℝ) m]) (by positivity)

theorem Lm_pos {m : ℕ} (hm : 2 ≤ m) : 0 < Lm m := by
  have hm' : (1:ℝ) < m := by exact_mod_cast hm
  exact div_pos (mul_pos (sub_pos.mpr hm') (by positivity)) (by positivity)

theorem graph_formula (m : ℕ) (a b c : ℝ) :
    ((m:ℝ)^2-1)*a + ((m:ℝ)-1)*(b+c) = Lm m * quad a b c (μ m) (μ m) (ν m) := by
  unfold Lm quad μ ν
  field_simp
  ring

private theorem variation_le (C D ε : ℝ) (hε : 0 < ε) (hD : 0 ≤ D)
    (h : ∀ t, 0 ≤ t → t ≤ ε → t*C ≤ t^2*D) : C ≤ 0 := by
  by_contra! hp
  let t := min ε (C/(D+1))
  have ht : 0 < t := lt_min hε (by positivity)
  have h₁ := h t ht.le (min_le_left _ _)
  have h₂ : t*(D+1) ≤ C := (le_div_iff₀ (by positivity : 0 < D+1)).mp (min_le_right _ _)
  linarith only [h₁, mul_le_mul_of_nonneg_left h₂ ht.le, sq_pos_of_pos ht]

theorem variation (C D ε : ℝ) (hε : 0 < ε) (hD : 0 ≤ D)
    (h : ∀ t, -ε ≤ t → t ≤ ε → t*C ≤ t^2*D) : C = 0 := by
  refine le_antisymm (variation_le C D ε hε hD fun t ht ht' =>
    h t (by linarith) ht') (neg_nonpos.mp ?_)
  apply variation_le (-C) D ε hε hD
  intro t ht ht'
  linarith only [h (-t) (by linarith) (by linarith)]

theorem extremal_lengths (m : ℕ) (a b c σ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ X Y Z : ℝ, 0 ≤ X → 0 ≤ Y → 0 ≤ Z → X+Y+Z=1 → quad a b c X Y Z ≤ σ)
    (he : quad a b c (μ m) (μ m) (ν m) = σ) :
    a = long m σ ∧ b = short m σ ∧ c = short m σ := by
  have hν := ν_pos m
  have hμ := hν.trans_le (ν_le_μ m)
  have hsum := μν_sum m
  have hle := ν_le_μ m
  have h₁ : ν m*(b-c) = 0 := by
    apply variation _ a _ hν ha
    intro t ht ht'
    have hq := h (μ m+t) (μ m-t) (ν m) (by linarith) (by linarith) hν.le (by linarith)
    unfold quad at he hq
    linarith only [he,hq]
  have hbc := sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_left hν.ne')
  subst c
  have h₂ : μ m*(a-b)+(ν m-μ m)*b = 0 := by
    apply variation _ b _ hν hb
    intro t ht ht'
    have hq := h (μ m+t) (μ m) (ν m-t) (by linarith) hμ.le (by linarith) (by linarith)
    unfold quad at he hq
    linarith only [he,hq]
  have hσ : 4*μ m*b = σ := by
    unfold quad at he
    linarith only [he, congrArg (fun z => 4*μ m*z) h₂, congrArg (fun z => 4*μ m*b*z) hsum]
  have hshort : b = short m σ := by
    rw [← hσ, short, μ]
    field_simp
  refine ⟨?_,hshort,hshort⟩
  apply mul_left_cancel₀ hμ.ne'
  calc
    μ m * a = (2*μ m-ν m)*b := by linarith only [h₂]
    _ = μ m * long m σ := by
      rw [← hσ, long, μ, ν]
      field_simp
      ring

/-- The exact loss of a probability vector with given class masses. -/
theorem deficit (m : ℕ) (σ X Y Z : ℝ) (hs : X+Y+Z=1) :
    σ - quad (long m σ) (short m σ) (short m σ) X Y Z =
      long m σ*(X-Y)^2 + (4*short m σ-long m σ)*(Z-ν m)^2 := by
  rw [show Y=1-X-Z by linarith only [hs]]
  unfold quad long short ν
  field_simp
  ring

theorem class_optimum (m : ℕ) (σ : ℝ) :
    quad (long m σ) (short m σ) (short m σ) (μ m) (μ m) (ν m) = σ := by
  have h := deficit m σ (μ m) (μ m) (ν m) (by linarith only [μν_sum m])
  simp only [sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at h
  exact (sub_eq_zero.mp h).symm

theorem deficit_pos (m : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    0 < long m σ ∧ 0 < 4*short m σ-long m σ := by
  refine ⟨by unfold long; positivity,?_⟩
  have he : 4*short m σ-long m σ = (2*(m:ℝ)+3)^2/(4*((m:ℝ)+1)^2)*σ := by
    unfold long short
    field_simp
    ring
  rw [he]
  positivity

theorem best_classes (m : ℕ) {σ : ℝ} (hσ : 0 < σ) (X Y Z : ℝ) (hs : X+Y+Z=1) :
    quad (long m σ) (short m σ) (short m σ) X Y Z ≤ σ ∧
      (quad (long m σ) (short m σ) (short m σ) X Y Z = σ ↔
        X = μ m ∧ Y = μ m ∧ Z = ν m) := by
  obtain ⟨hp,hq⟩ := deficit_pos m hσ
  have hd := deficit m σ X Y Z hs
  have h₁ := mul_nonneg hp.le (sq_nonneg (X-Y))
  have h₂ := mul_nonneg hq.le (sq_nonneg (Z-ν m))
  refine ⟨by linarith only [hd,h₁,h₂],?_⟩
  constructor
  · intro h
    have hxy : X = Y := by
      by_contra hh
      linarith only [hd,h,h₂,mul_pos hp (sq_pos_of_ne_zero (sub_ne_zero.mpr hh))]
    have hz : Z = ν m := by
      by_contra hh
      linarith only [hd,h,h₁,mul_pos hq (sq_pos_of_ne_zero (sub_ne_zero.mpr hh))]
    exact ⟨by linarith only [hs,hxy,hz,μν_sum m],by linarith only [hs,hxy,hz,μν_sum m],hz⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact class_optimum m σ

#print axioms extremal_lengths
#print axioms deficit
#print axioms best_classes
end OddCycle.Tomar.Rigid
