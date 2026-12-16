import TourOrder

/-! # A monotone turn of at most one revolution has no alternating projections -/
open scoped Fin.NatCast
noncomputable section
namespace OddCycle.Tour

def proj (A B t : ℝ) : ℝ := A*Real.cos t+B*Real.sin t

theorem period (A B t : ℝ) : proj A B (t+2*Real.pi) = proj A B t := by
  rw [proj,Real.cos_add_two_pi,Real.sin_add_two_pi]
  rfl

/-- A negative value between two positive values costs more than half a turn. -/
theorem halfturn (A B a b c : ℝ) (hab : a ≤ b) (hbc : b ≤ c)
    (ha : 0 < proj A B a) (hb : proj A B b < 0) (hc : 0 < proj A B c) :
    Real.pi < c-a := by
  by_contra! h
  rcases h.eq_or_lt with he|hl
  · have he' : c=a+Real.pi := by linarith only [he]
    rw [he',proj,Real.cos_add_pi,Real.sin_add_pi] at hc
    unfold proj at ha
    linarith only [hc,ha]
  have h₁ : a < b := hab.lt_of_ne (by intro he; rw [he] at ha; exact ha.not_ge hb.le)
  have h₂ := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr (h₁.trans_le hbc)) hl
  have h₃ := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hbc)
    (show c-b ≤ Real.pi by linarith only [hab,hl])
  have h₄ := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hab)
    (show b-a ≤ Real.pi by linarith only [hbc,hl])
  have he : Real.sin (c-b)*proj A B a + Real.sin (b-a)*proj A B c =
      Real.sin (c-a)*proj A B b := by
    simp only [Real.sin_sub,proj]
    ring
  exact (mul_neg_of_pos_of_neg h₂ hb).not_ge
    ((add_nonneg (mul_nonneg h₃ ha.le) (mul_nonneg h₄ hc.le)).trans_eq he)

theorem not_four (A B a b c d : ℝ) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hda : d ≤ a+2*Real.pi) (ha : 0 < proj A B a) (hb : proj A B b < 0)
    (hc : 0 < proj A B c) (hd : proj A B d < 0) : False := by
  have h₁ := halfturn A B a b c hab hbc ha hb hc
  have h₂ := halfturn A B c d (a+2*Real.pi) hcd hda hc hd (by rw [period]; exact ha)
  linarith only [h₁,h₂]

variable {n : ℕ} [NeZero n]

def unwrap (θ : Fin n → ℝ) (z : Fin n) (i : ℕ) : ℝ :=
  if z.val+i<n then θ (z+(i:Fin n)) else θ (z+(i:Fin n))+2*Real.pi

theorem val_shift (z : Fin n) (i : ℕ) (hi : i < n) :
    (z+(i:Fin n)).val = if z.val+i<n then z.val+i else z.val+i-n := by
  rw [Fin.val_add,Fin.val_cast_of_lt hi]
  split
  next h => exact Nat.mod_eq_of_lt h
  next h =>
    have he : z.val+i = z.val+i-n+n := by omega
    rw [he,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    omega

theorem unwrap_le (θ : Fin n → ℝ) (hθ : Monotone θ)
    (ht : ∀ i j, θ i ≤ θ j+2*Real.pi) (z : Fin n)
    (i j : ℕ) (hij : i ≤ j) (hj : j < n) :
    unwrap θ z i ≤ unwrap θ z j ∧ unwrap θ z j ≤ unwrap θ z i + 2*Real.pi := by
  have hi := hij.trans_lt hj
  have he := val_shift z i hi
  have hf := val_shift z j hj
  unfold unwrap
  by_cases hx : z.val+i<n <;> by_cases hy : z.val+j<n <;> simp only [hx,hy,if_true,if_false]
  · refine ⟨hθ ?_,ht _ _⟩
    rw [Fin.le_def,he,hf,if_pos hx,if_pos hy]
    omega
  · refine ⟨ht _ _, add_le_add_right (hθ ?_) _⟩
    rw [Fin.le_def,he,hf,if_pos hx,if_neg hy]
    omega
  · omega
  · refine ⟨add_le_add_right (hθ ?_) _, add_le_add_right (ht _ _) _⟩
    rw [Fin.le_def,he,hf,if_neg hx,if_neg hy]
    omega

theorem positive {w g : ℝ} (h : 0 ≤ w) (he : 0 < w*g) : 0 < g := by
  by_contra! hg
  exact he.not_ge (mul_nonpos_of_nonneg_of_nonpos h hg)

theorem negative {w g : ℝ} (h : 0 ≤ w) (he : w*g < 0) : g < 0 := by
  by_contra! hg
  exact he.not_ge (mul_nonneg h hg)

theorem run_of_turn (v θ : Fin n → ℝ) (A B c : ℝ) (hθ : Monotone θ)
    (ht : ∀ i j, θ i ≤ θ j+2*Real.pi)
    (he : ∀ i, ∃ w : ℝ, 0 ≤ w ∧ v (i+1)-v i=w*proj A B (θ i)) :
    Run {i | c < v i} := by
  apply run_of_steps
  intro z i j k l hij hjk hkl hl hi hj hk hl'
  have hh (t : ℕ) : ∃ w : ℝ, 0 ≤ w ∧ diff v z t=w*proj A B (unwrap θ z t) := by
    obtain ⟨w,hw,hw'⟩ := he (z+(t:Fin n))
    refine ⟨w,hw,?_⟩
    unfold unwrap
    split
    · exact hw'
    · rw [period]
      exact hw'
  obtain ⟨wi,hwi,hei⟩ := hh i
  obtain ⟨wj,hwj,hej⟩ := hh j
  obtain ⟨wk,hwk,hek⟩ := hh k
  obtain ⟨wl,hwl,hel⟩ := hh l
  rw [hei] at hi
  rw [hej] at hj
  rw [hek] at hk
  rw [hel] at hl'
  exact not_four A B _ _ _ _ (unwrap_le θ hθ ht z i j hij.le (by omega)).1
    (unwrap_le θ hθ ht z j k hjk.le (by omega)).1
    (unwrap_le θ hθ ht z k l hkl.le hl).1
    (unwrap_le θ hθ ht z i l (by omega) hl).2
    (positive hwi hi) (negative hwj hj) (positive hwk hk) (negative hwl hl')

#print axioms halfturn
#print axioms run_of_turn
end OddCycle.Tour
