/-
Adapted on 16 Dec 2026 for Lean 4.24 from Tejasvi Singh Tomar's
euclidean-prices-tensors-graphs, anc/lean, 9f03cecf86ec89d913babc70d65d04c19db5d66b.
Apache License 2.0. See upstream/LICENSE. Changes described in README.md.
-/
import CapsetPaper.PartII.Maj.LemmaS
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Convex.Segment

/-!
# Planar toolkit (Proposition 10.4, majorization)

Polar form `polar r φ = r e^{iφ}`, the cross and dot products, the law of cosines, directions of
nonnegative combinations (`dir_between2`, `dir_between_sum`), the trigonometric lemma `trig_nonneg`,
and the **window crossing lemma** `window_cross`: a segment between points `X`, `W` that lie in
cones of angle `≤ π` at both ends of a window `[A, B]` (on opposite sides) meets the window.
-/

section

namespace CapsetPaper.PartII.Maj

open Set Complex

/-- `r e^{iφ}`. -/
noncomputable def polar (r φ : ℝ) : ℂ := (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)

theorem polar_re (r φ : ℝ) : (polar r φ).re = r * Real.cos φ := by
  simp [polar, Complex.exp_ofReal_mul_I_re]

theorem polar_im (r φ : ℝ) : (polar r φ).im = r * Real.sin φ := by
  simp [polar, Complex.exp_ofReal_mul_I_im]

theorem polar_eq (r φ : ℝ) : polar r φ = ⟨r * Real.cos φ, r * Real.sin φ⟩ :=
  Complex.ext (polar_re r φ) (polar_im r φ)

theorem norm_polar {r : ℝ} (hr : 0 ≤ r) (φ : ℝ) : ‖polar r φ‖ = r := by
  simp [polar, Complex.norm_exp_ofReal_mul_I, abs_of_nonneg hr]

theorem polar_zero (φ : ℝ) : polar 0 φ = 0 := by simp [polar]

theorem polar_add_two_pi (r φ : ℝ) : polar r (φ + 2 * Real.pi) = polar r φ := by
  rw [polar_eq, polar_eq, Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem polar_add_pi (r φ : ℝ) : polar r (φ + Real.pi) = -polar r φ := by
  apply Complex.ext <;> simp [polar_re, polar_im, Real.cos_add_pi, Real.sin_add_pi]

theorem polar_sub_two_pi (r φ : ℝ) : polar r (φ - 2 * Real.pi) = polar r φ := by
  rw [← polar_add_two_pi r (φ - 2 * Real.pi), sub_add_cancel]

theorem polar_mul_exp (r φ ψ : ℝ) :
    polar r φ * Complex.exp ((ψ : ℂ) * Complex.I) = polar r (φ + ψ) := by
  simp only [polar, mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

theorem polar_smul (t ρ φ : ℝ) : (t : ℂ) * polar ρ φ = polar (t * ρ) φ := by
  simp only [polar]; push_cast; ring

theorem norm_polar_sub_same {a b φ : ℝ} : ‖polar a φ - polar b φ‖ = |a - b| := by
  have : polar a φ - polar b φ = ((a - b : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := by
    simp only [polar]; push_cast; ring
  rw [this, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs]

/-- The cross product `z × w = Im(z̄ w)`. -/
def cross (z w : ℂ) : ℝ := z.re * w.im - z.im * w.re

/-- The dot product `z · w = Re(z̄ w)`. -/
def dot (z w : ℂ) : ℝ := z.re * w.re + z.im * w.im

theorem cross_polar (r φ s ψ : ℝ) : cross (polar r φ) (polar s ψ) = r * s * Real.sin (ψ - φ) := by
  simp only [cross, polar_re, polar_im, Real.sin_sub]; ring

theorem dot_polar (r φ s ψ : ℝ) : dot (polar r φ) (polar s ψ) = r * s * Real.cos (ψ - φ) := by
  simp only [dot, polar_re, polar_im, Real.cos_sub]; ring

/-- **Law of cosines.** -/
theorem norm_sub_polar_sq (r φ s ψ : ℝ) :
    ‖polar r φ - polar s ψ‖ ^ 2 = r ^ 2 + s ^ 2 - 2 * r * s * Real.cos (φ - ψ) := by
  rw [norm_sq_eq]
  simp only [Complex.sub_re, Complex.sub_im, polar_re, polar_im, Real.cos_sub]
  have h1 := Real.sin_sq_add_cos_sq φ
  have h2 := Real.sin_sq_add_cos_sq ψ
  linear_combination r ^ 2 * h1 + s ^ 2 * h2

/-- `r e^{iα} + s e^{iβ}` has a direction between `α` and `β` when `0 ≤ β - α ≤ π`. -/
theorem dir_between2 {α β r s : ℝ} (hab : α ≤ β) (hπ : β - α ≤ Real.pi) (hr : 0 ≤ r)
    (hs : 0 ≤ s) : ∃ ρ γ, 0 ≤ ρ ∧ γ ∈ Icc α β ∧ polar r α + polar s β = polar ρ γ := by
  set Δ := β - α with hΔ
  have hΔ0 : 0 ≤ Δ := by linarith
  set w : ℂ := (r : ℂ) + polar s Δ with hw
  have hsum : polar r α + polar s β = w * Complex.exp ((α : ℂ) * Complex.I) := by
    rw [hw, add_mul, polar_mul_exp, show Δ + α = β by rw [hΔ]; ring]
    simp only [polar]
  by_cases hw0 : w = 0
  · refine ⟨0, α, le_refl _, ⟨le_refl _, hab⟩, ?_⟩
    rw [hsum, hw0, zero_mul, polar_zero]
  refine ⟨‖w‖, α + Complex.arg w, norm_nonneg _, ⟨?_, ?_⟩, ?_⟩
  · have : 0 ≤ Complex.arg w := by
      rw [Complex.arg_nonneg_iff, hw]
      simp only [Complex.add_im, Complex.ofReal_im, polar_im, zero_add]
      exact mul_nonneg hs (Real.sin_nonneg_of_nonneg_of_le_pi hΔ0 hπ)
    linarith
  · -- `arg w ≤ Δ` via the cosine
    have harg0 : 0 ≤ Complex.arg w := by
      rw [Complex.arg_nonneg_iff, hw]
      simp only [Complex.add_im, Complex.ofReal_im, polar_im, zero_add]
      exact mul_nonneg hs (Real.sin_nonneg_of_nonneg_of_le_pi hΔ0 hπ)
    have hnorm : 0 < ‖w‖ := norm_pos_iff.2 hw0
    have hre : w.re = r + s * Real.cos Δ := by
      rw [hw]; simp only [Complex.add_re, Complex.ofReal_re, polar_re]
    have hnsq : ‖w‖ ^ 2 = r ^ 2 + s ^ 2 + 2 * r * s * Real.cos Δ := by
      rw [norm_sq_eq, hre, hw]
      simp only [Complex.add_im, Complex.ofReal_im, polar_im, zero_add]
      have := Real.sin_sq_add_cos_sq Δ
      linear_combination s ^ 2 * this
    have hkey : ‖w‖ * Real.cos Δ ≤ w.re := by
      rw [hre]
      have hc1 : Real.cos Δ ≤ 1 := Real.cos_le_one _
      have hc2 : -1 ≤ Real.cos Δ := Real.neg_one_le_cos _
      rcases le_total 0 (Real.cos Δ) with hc | hc
      · -- both sides nonneg; compare squares
        have hrhs : 0 ≤ r + s * Real.cos Δ := by positivity
        have hsq : (‖w‖ * Real.cos Δ) ^ 2 ≤ (r + s * Real.cos Δ) ^ 2 := by
          rw [mul_pow, hnsq]
          nlinarith [mul_nonneg (mul_nonneg hr hr) (sub_nonneg.2 (sq_le_one_iff_abs_le_one _ |>.2
            (abs_le.2 ⟨hc2, hc1⟩))), mul_nonneg (mul_nonneg (mul_nonneg hr hs) hc)
            (sub_nonneg.2 (sq_le_one_iff_abs_le_one _ |>.2 (abs_le.2 ⟨hc2, hc1⟩)))]
        exact abs_le_of_sq_le_sq' hsq hrhs |>.2
      · rcases le_total 0 (r + s * Real.cos Δ) with h0 | h0
        · nlinarith [norm_nonneg w]
        · -- both sides nonpositive
          have hsq : (r + s * Real.cos Δ) ^ 2 ≤ (‖w‖ * Real.cos Δ) ^ 2 := by
            rw [mul_pow, hnsq]
            have h1c : 0 ≤ 1 - Real.cos Δ ^ 2 := by nlinarith
            have hneg : r + 2 * s * Real.cos Δ ≤ 0 := by nlinarith
            nlinarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h1c hr) hneg]
          have habs := sq_le_sq.1 hsq
          have hb : ‖w‖ * Real.cos Δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (norm_nonneg w) hc
          rw [abs_of_nonpos h0, abs_of_nonpos hb] at habs
          linarith
    have hcos : Real.cos Δ ≤ Real.cos (Complex.arg w) := by
      rw [Complex.cos_arg hw0, le_div_iff₀ hnorm]
      linarith [hkey, mul_comm (‖w‖) (Real.cos Δ)]
    by_contra hlt
    push_neg at hlt
    have := Real.cos_lt_cos_of_nonneg_of_le_pi hΔ0 (Complex.arg_le_pi w) (by linarith)
    linarith
  · rw [hsum]
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w]
    rw [polar, mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring

/-- **Directions of nonnegative combinations**: vectors with directions in an arc `[α, β]` of
length `≤ π` sum to a vector with direction in `[α, β]`. -/
theorem dir_between_sum {ι : Type*} (s : Finset ι) (r φ : ι → ℝ) {α β : ℝ} (hab : α ≤ β)
    (hπ : β - α ≤ Real.pi) (hr : ∀ i ∈ s, 0 ≤ r i) (hφ : ∀ i ∈ s, φ i ∈ Icc α β) :
    ∃ ρ γ, 0 ≤ ρ ∧ γ ∈ Icc α β ∧ ∑ i ∈ s, polar (r i) (φ i) = polar ρ γ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, α, le_refl _, ⟨le_refl _, hab⟩, by simp [polar_zero]⟩
  | insert a s has ih =>
    obtain ⟨ρ, γ, hρ, hγ, hsum⟩ := ih (fun i hi => hr i (Finset.mem_insert_of_mem hi))
      (fun i hi => hφ i (Finset.mem_insert_of_mem hi))
    have ha := hφ a (Finset.mem_insert_self a s)
    have hra := hr a (Finset.mem_insert_self a s)
    rw [Finset.sum_insert has, hsum]
    rcases le_total (φ a) γ with h | h
    · obtain ⟨ρ', γ', hρ', hγ', he⟩ := dir_between2 h (by linarith [hγ.2, ha.1]) hra hρ
      exact ⟨ρ', γ', hρ', ⟨by linarith [hγ'.1, ha.1], by linarith [hγ'.2, hγ.2]⟩, he⟩
    · obtain ⟨ρ', γ', hρ', hγ', he⟩ := dir_between2 h (by linarith [hγ.1, ha.2]) hρ hra
      exact ⟨ρ', γ', hρ', ⟨by linarith [hγ'.1, hγ.1], by linarith [hγ'.2, ha.2]⟩,
        by rw [add_comm]; exact he⟩

/-- **Trigonometric lemma**: if `u sin β = v sin α` with `α, β ∈ [0, π)` and `α + β ≤ π`, then
`u cos β + v cos α ≥ 0` (multiply by `sin α`: `u sin (α + β)`). -/
theorem trig_nonneg {u v α β : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hα0 : 0 ≤ α) (hαπ : α < Real.pi)
    (hβ0 : 0 ≤ β) (hβπ : β < Real.pi) (hsum : α + β ≤ Real.pi)
    (h : u * Real.sin β = v * Real.sin α) : 0 ≤ u * Real.cos β + v * Real.cos α := by
  have hsa : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα0 hαπ.le
  have hkey : Real.sin α * (u * Real.cos β + v * Real.cos α) = u * Real.sin (α + β) := by
    rw [Real.sin_add]
    linear_combination (-Real.cos α) * h
  have hs : 0 ≤ Real.sin (α + β) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hsum
  rcases eq_or_lt_of_le hsa with h0 | hpos
  · -- `sin α = 0`, so `α = 0`
    have hα : α = 0 := by
      by_contra hne
      have : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne hα0 (Ne.symm hne)) hαπ
      linarith
    subst hα
    rw [Real.sin_zero, mul_zero] at h
    rw [Real.cos_zero, mul_one]
    rcases mul_eq_zero.1 h with hu0 | hsb
    · rw [hu0]; simp [hv]
    · have hβ : β = 0 := by
        by_contra hne
        have : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne hβ0 (Ne.symm hne)) hβπ
        linarith
      rw [hβ, Real.cos_zero]; linarith
  · exact (mul_nonneg_iff_of_pos_left hpos).1 (by rw [hkey]; exact mul_nonneg hu hs)

/-- `sin φ = 0` on `[0, π]` only at the ends. -/
theorem eq_zero_or_pi_of_sin {φ : ℝ} (h0 : 0 ≤ φ) (hπ : φ ≤ Real.pi) (hs : Real.sin φ = 0) :
    φ = 0 ∨ φ = Real.pi := by
  by_contra h
  push_neg at h
  have := Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne h0 (Ne.symm h.1)) (lt_of_le_of_ne hπ h.2)
  linarith

/-- On a segment: `‖X - P‖ + ‖P - W‖ = ‖X - W‖` for `P = W + λ (X - W)`, `λ ∈ [0, 1]`. -/
theorem norm_add_norm_of_seg {X W : ℂ} {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    ‖X - (W + lam * (X - W))‖ + ‖(W + lam * (X - W)) - W‖ = ‖X - W‖ := by
  have e1 : X - (W + lam * (X - W)) = ((1 - lam : ℝ) : ℂ) * (X - W) := by push_cast; ring
  have e2 : (W + lam * (X - W)) - W = (lam : ℂ) * (X - W) := by ring
  rw [e1, e2, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (by linarith), abs_of_nonneg h0]
  ring

/-- Real version of `norm_add_norm_of_seg`. -/
theorem norm_add_norm_of_between {a b w : ℝ} (h : (a ≤ w ∧ w ≤ b) ∨ (b ≤ w ∧ w ≤ a)) :
    ‖(a : ℂ) - w‖ + ‖(w : ℂ) - b‖ = ‖(a : ℂ) - b‖ := by
  simp only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    ring
  · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    ring

set_option maxHeartbeats 800000 in
/-- **Window crossing**, normalized frame: window `[0, c]` on the real axis. -/
theorem window_cross0 {X W : ℂ} {c r r' s s' φ ψ φ' ψ' : ℝ} (hc : 0 ≤ c)
    (hr : 0 ≤ r) (hX : X = polar r φ) (hr' : 0 ≤ r') (hW : W = polar r' ψ)
    (hψ : ψ ≤ 0) (hφ : 0 ≤ φ) (hA : φ - ψ ≤ Real.pi)
    (hs : 0 ≤ s) (hXB : X = c + polar s φ') (hs' : 0 ≤ s') (hWB : W = c + polar s' ψ')
    (hφ' : φ' ≤ Real.pi) (hψ' : Real.pi ≤ ψ') (hB' : ψ' - φ' ≤ Real.pi) :
    ∃ w : ℝ, w ∈ Icc 0 c ∧ ‖X - w‖ + ‖(w : ℂ) - W‖ = ‖X - W‖ := by
  have hpi := Real.pi_pos
  have hφπ : φ ≤ Real.pi := by linarith
  have hψπ : -Real.pi ≤ ψ := by linarith
  have hφ'0 : 0 ≤ φ' := by linarith
  have hψ'2 : ψ' ≤ 2 * Real.pi := by linarith
  -- coordinates
  have hx1 : X.re = r * Real.cos φ := by rw [hX, polar_re]
  have hx2 : X.im = r * Real.sin φ := by rw [hX, polar_im]
  have hw1 : W.re = r' * Real.cos ψ := by rw [hW, polar_re]
  have hw2 : W.im = r' * Real.sin ψ := by rw [hW, polar_im]
  have hx1' : X.re = c + s * Real.cos φ' := by rw [hXB]; simp [polar_re]
  have hx2' : X.im = s * Real.sin φ' := by rw [hXB]; simp [polar_im]
  have hw1' : W.re = c + s' * Real.cos ψ' := by rw [hWB]; simp [polar_re]
  have hw2' : W.im = s' * Real.sin ψ' := by rw [hWB]; simp [polar_im]
  have hsφ : 0 ≤ Real.sin φ := Real.sin_nonneg_of_nonneg_of_le_pi hφ hφπ
  have hsψ : Real.sin ψ ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le hψ hψπ
  have hX2 : 0 ≤ X.im := by rw [hx2]; exact mul_nonneg hr hsφ
  have hW2 : W.im ≤ 0 := by rw [hw2]; exact mul_nonpos_of_nonneg_of_nonpos hr' hsψ
  rcases lt_or_ge 0 (X.im - W.im) with hpos | hle
  · -- generic case: the unique crossing
    set lam : ℝ := -W.im / (X.im - W.im) with hlam
    have hl0 : 0 ≤ lam := div_nonneg (by linarith) hpos.le
    have hl1 : lam ≤ 1 := by rw [hlam, div_le_one hpos]; linarith
    set P : ℂ := W + lam * (X - W) with hP
    have hlm : lam * (X.im - W.im) = -W.im := by
      rw [hlam]; exact div_mul_cancel₀ _ hpos.ne'
    have him0 : (1 - lam) * W.im + lam * X.im = 0 := by linear_combination hlm
    have hPim : P.im = 0 := by
      rw [hP]; simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.sub_im, Complex.sub_re, zero_mul, add_zero]
      linear_combination hlm
    have hPre : P.re = (1 - lam) * W.re + lam * X.re := by
      rw [hP]; simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.sub_re, Complex.sub_im, zero_mul, sub_zero]; ring
    refine ⟨P.re, ⟨?_, ?_⟩, ?_⟩
    · -- `0 ≤ P.re`: cone at `0`
      have hαπ : φ < Real.pi := by
        rcases lt_or_eq_of_le hφπ with h | h
        · exact h
        · exfalso
          have hψ0 : ψ = 0 := le_antisymm hψ (by linarith)
          rw [hx2, h, Real.sin_pi, mul_zero] at hpos
          rw [hw2, hψ0, Real.sin_zero, mul_zero] at hpos
          linarith
      have hβπ : -ψ < Real.pi := by
        rcases lt_or_eq_of_le hψπ with h | h
        · linarith
        · exfalso
          have hφ0 : φ = 0 := le_antisymm (by linarith) hφ
          rw [hx2, hφ0, Real.sin_zero, mul_zero] at hpos
          rw [hw2, ← h, Real.sin_neg, Real.sin_pi, neg_zero, mul_zero] at hpos
          linarith
      have him1 : (1 - lam) * (r' * Real.sin ψ) + lam * (r * Real.sin φ) = 0 := by
        rw [← hx2, ← hw2]; exact him0
      have key := trig_nonneg (u := (1 - lam) * r') (v := lam * r) (α := φ) (β := -ψ)
        (mul_nonneg (by linarith) hr') (mul_nonneg hl0 hr) hφ hαπ (by linarith) hβπ
        (by linarith) (by rw [Real.sin_neg]; linear_combination -him1)
      rw [Real.cos_neg] at key
      rw [hPre, hx1, hw1]; linarith [key]
    · -- `P.re ≤ c`: cone at `c`
      have hαπ : Real.pi - φ' < Real.pi := by
        rcases lt_or_eq_of_le hφ'0 with h | h
        · linarith
        · exfalso
          have hψπ' : ψ' = Real.pi := le_antisymm (by linarith) hψ'
          rw [hx2', ← h, Real.sin_zero, mul_zero] at hpos
          rw [hw2', hψπ', Real.sin_pi, mul_zero] at hpos
          linarith
      have hβπ : ψ' - Real.pi < Real.pi := by
        rcases lt_or_eq_of_le hψ'2 with h | h
        · linarith
        · exfalso
          have hφπ' : φ' = Real.pi := le_antisymm hφ' (by linarith)
          rw [hx2', hφπ', Real.sin_pi, mul_zero] at hpos
          rw [hw2', h, Real.sin_two_pi, mul_zero] at hpos
          linarith
      have him1 : (1 - lam) * (s' * Real.sin ψ') + lam * (s * Real.sin φ') = 0 := by
        rw [← hx2', ← hw2']; exact him0
      have key := trig_nonneg (u := (1 - lam) * s') (v := lam * s) (α := Real.pi - φ')
        (β := ψ' - Real.pi) (mul_nonneg (by linarith) hs') (mul_nonneg hl0 hs) (by linarith)
        hαπ (by linarith) hβπ (by linarith)
        (by rw [Real.sin_pi_sub, Real.sin_sub_pi]; linear_combination -him1)
      rw [Real.cos_pi_sub, Real.cos_sub_pi] at key
      rw [hPre, hx1', hw1']; linarith [key]
    · have hPc : ((P.re : ℝ) : ℂ) = P := Complex.ext (by simp) (by simp [hPim])
      rw [hPc, hP]
      exact norm_add_norm_of_seg hl0 hl1
  · -- both on the real axis
    have hxi : X.im = 0 := by linarith
    have hwi : W.im = 0 := by linarith
    have hXr : X = (X.re : ℂ) := Complex.ext (by simp) (by simp [hxi])
    have hWr : W = (W.re : ℂ) := Complex.ext (by simp) (by simp [hwi])
    -- degenerate radii
    by_cases hr0 : r = 0
    · refine ⟨0, ⟨le_refl _, hc⟩, ?_⟩
      have : X = 0 := by rw [hX, hr0, polar_zero]
      rw [this]; simp
    by_cases hr0' : r' = 0
    · refine ⟨0, ⟨le_refl _, hc⟩, ?_⟩
      have : W = 0 := by rw [hW, hr0', polar_zero]
      rw [this]; simp
    by_cases hs0 : s = 0
    · refine ⟨c, ⟨hc, le_refl _⟩, ?_⟩
      have : X = c := by rw [hXB, hs0, polar_zero, add_zero]
      rw [this]; simp
    by_cases hs0' : s' = 0
    · refine ⟨c, ⟨hc, le_refl _⟩, ?_⟩
      have : W = c := by rw [hWB, hs0', polar_zero, add_zero]
      rw [this]; simp
    have hrp : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
    have hrp' : 0 < r' := lt_of_le_of_ne hr' (Ne.symm hr0')
    have hsp : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
    have hsp' : 0 < s' := lt_of_le_of_ne hs' (Ne.symm hs0')
    have sφ : Real.sin φ = 0 := by
      rw [hx2] at hxi; rcases mul_eq_zero.1 hxi with h | h
      · exact absurd h hr0
      · exact h
    have sψ : Real.sin (-ψ) = 0 := by
      rw [hw2] at hwi; rw [Real.sin_neg]; rcases mul_eq_zero.1 hwi with h | h
      · exact absurd h hr0'
      · rw [h, neg_zero]
    have sφ' : Real.sin φ' = 0 := by
      rw [hx2'] at hxi; rcases mul_eq_zero.1 hxi with h | h
      · exact absurd h hs0
      · exact h
    have sψ' : Real.sin (ψ' - Real.pi) = 0 := by
      rw [hw2'] at hwi; rw [Real.sin_sub_pi]; rcases mul_eq_zero.1 hwi with h | h
      · exact absurd h hs0'
      · rw [h, neg_zero]
    rcases eq_zero_or_pi_of_sin hφ hφπ sφ with eφ | eφ <;>
    rcases eq_zero_or_pi_of_sin (by linarith) (by linarith) sψ with eψ | eψ
    · -- `φ = 0`, `ψ = 0`: both on the positive axis
      have ex : X.re = r := by rw [hx1, eφ, Real.cos_zero, mul_one]
      have ew : W.re = r' := by
        rw [hw1, show ψ = 0 by linarith, Real.cos_zero, mul_one]
      rcases eq_zero_or_pi_of_sin hφ'0 hφ' sφ' with eφ' | eφ'
      · -- `X` beyond `c`; then `ψ' = π`, `W` before `c`
        have hψπ' : ψ' = Real.pi := le_antisymm (by linarith) hψ'
        have exc : c < X.re := by rw [hx1', eφ', Real.cos_zero, mul_one]; linarith
        have ewc : W.re < c := by rw [hw1', hψπ', Real.cos_pi]; linarith
        refine ⟨c, ⟨hc, le_refl _⟩, ?_⟩
        rw [hXr, hWr]
        exact norm_add_norm_of_between (Or.inr ⟨ewc.le, exc.le⟩)
      · have exc : X.re < c := by rw [hx1', eφ', Real.cos_pi]; linarith
        refine ⟨X.re, ⟨by rw [ex]; exact hr, exc.le⟩, ?_⟩
        rw [hXr]; simp
    · -- `φ = 0`, `ψ = -π`: `X > 0 > W`
      have ex : X.re = r := by rw [hx1, eφ, Real.cos_zero, mul_one]
      have ew : W.re = -r' := by
        rw [hw1, show ψ = -Real.pi by linarith, Real.cos_neg, Real.cos_pi]; ring
      refine ⟨0, ⟨le_refl _, hc⟩, ?_⟩
      rw [hXr, hWr]
      exact norm_add_norm_of_between (Or.inr ⟨by linarith, by linarith⟩)
    · -- `φ = π`, `ψ = 0`: `X < 0 < W`
      have ex : X.re = -r := by rw [hx1, eφ, Real.cos_pi]; ring
      have ew : W.re = r' := by
        rw [hw1, show ψ = 0 by linarith, Real.cos_zero, mul_one]
      refine ⟨0, ⟨le_refl _, hc⟩, ?_⟩
      rw [hXr, hWr]
      exact norm_add_norm_of_between (Or.inl ⟨by linarith, by linarith⟩)
    · -- `φ = π`, `ψ = -π`: excluded by `φ - ψ ≤ π`
      exfalso; linarith

/-- **Window crossing.** -/
theorem window_cross {A B X W : ℂ} {c ω r r' s s' φ ψ φ' ψ' : ℝ} (hc : 0 ≤ c)
    (hB : B = A + polar c ω)
    (hr : 0 ≤ r) (hX : X = A + polar r φ) (hr' : 0 ≤ r') (hW : W = A + polar r' ψ)
    (hψω : ψ ≤ ω) (hωφ : ω ≤ φ) (hA : φ - ψ ≤ Real.pi)
    (hs : 0 ≤ s) (hXB : X = B + polar s φ') (hs' : 0 ≤ s') (hWB : W = B + polar s' ψ')
    (hφ'ω : φ' ≤ ω + Real.pi) (hωψ' : ω + Real.pi ≤ ψ') (hB' : ψ' - φ' ≤ Real.pi) :
    ∃ w ∈ segment ℝ A B, ‖X - w‖ + ‖w - W‖ = ‖X - W‖ := by
  set e : ℂ := Complex.exp (((-ω : ℝ) : ℂ) * Complex.I) with he
  set e' : ℂ := Complex.exp ((ω : ℂ) * Complex.I) with he'
  have hee : e * e' = 1 := by
    rw [he, he', ← Complex.exp_add]; push_cast; ring_nf; exact Complex.exp_zero
  have hne : ‖e'‖ = 1 := Complex.norm_exp_ofReal_mul_I ω
  have hrot : ∀ ρ θ : ℝ, polar ρ θ * e = polar ρ (θ - ω) := by
    intro ρ θ; rw [he, polar_mul_exp]; ring_nf
  have hBc : polar c ω * e = (c : ℂ) := by
    rw [hrot, sub_self, polar_eq, Real.cos_zero, Real.sin_zero, mul_one, mul_zero]; rfl
  obtain ⟨w0, hw0, heq⟩ := window_cross0 (X := (X - A) * e) (W := (W - A) * e) (c := c)
    (r := r) (r' := r') (s := s) (s' := s') (φ := φ - ω) (ψ := ψ - ω) (φ' := φ' - ω)
    (ψ' := ψ' - ω) hc hr (by rw [hX, add_sub_cancel_left, hrot]) hr'
    (by rw [hW, add_sub_cancel_left, hrot]) (by linarith) (by linarith) (by linarith) hs
    (by rw [hXB, hB, show A + polar c ω + polar s φ' - A = polar c ω + polar s φ' by ring,
      add_mul, hBc, hrot]) hs'
    (by rw [hWB, hB, show A + polar c ω + polar s' ψ' - A = polar c ω + polar s' ψ' by ring,
      add_mul, hBc, hrot]) (by linarith) (by linarith) (by linarith)
  refine ⟨A + (w0 : ℂ) * e', ?_, ?_⟩
  · -- in the segment
    have hc0 : 0 ≤ c := hc
    rcases eq_or_lt_of_le hc0 with h0 | hpos
    · have hw00 : w0 = 0 := le_antisymm (h0 ▸ hw0.2) hw0.1
      rw [hw00]; simp only [Complex.ofReal_zero, zero_mul, add_zero]
      exact left_mem_segment ℝ A B
    · refine ⟨1 - w0 / c, w0 / c, by
        have := hw0.2; rw [sub_nonneg, div_le_one hpos]; exact this,
        div_nonneg hw0.1 hpos.le, by ring, ?_⟩
      rw [hB, polar, ← he']
      simp only [Complex.real_smul]
      have hcw : ((w0 / c : ℝ) : ℂ) * (c : ℂ) = (w0 : ℂ) := by
        rw [← Complex.ofReal_mul, div_mul_cancel₀ _ hpos.ne']
      have h1 : ((1 - w0 / c : ℝ) : ℂ) = 1 - ((w0 / c : ℝ) : ℂ) := by push_cast; ring
      rw [h1, mul_add, ← mul_assoc, hcw]
      ring
  · have hXe : X - (A + (w0 : ℂ) * e') = ((X - A) * e - w0) * e' := by
      rw [sub_mul, mul_assoc, hee, mul_one]; ring
    have hWe : A + (w0 : ℂ) * e' - W = ((w0 : ℂ) - (W - A) * e) * e' := by
      rw [sub_mul, mul_assoc (W - A), hee, mul_one]; ring
    have hXW : X - W = ((X - A) * e - (W - A) * e) * e' := by
      rw [sub_mul, mul_assoc, mul_assoc, hee, mul_one, mul_one]; ring
    rw [hXe, hWe, hXW, norm_mul, norm_mul, norm_mul, hne, mul_one, mul_one, mul_one]
    exact heq

end CapsetPaper.PartII.Maj

end
