import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The finite mass calculation for stability

Input: the homogeneous capacity bound on three uniformly sampled classes.
The diagonal terms on the long classes are their internal ordered means.
No negative type assumption is used. The localization of the classes and
the sharp asymptotic cost of splitting a class are separate arguments.
-/
noncomputable section
namespace OddCycle.Stability

def gap (a b c h k x y z : ℝ) : ℝ :=
  (x+y+z)^2 - 2*(h*x^2 + k*y^2 + 2*(a*x*y + b*x*z + c*y*z))

def feasible (a b c h k : ℝ) : Prop :=
  ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → 0 ≤ gap a b c h k x y z

/-- One-dimensional restriction of copositivity, including a zero trial gap. -/
theorem perturbation (q h r e : ℝ) (hh : 0 ≤ h) (hr : 0 ≤ r) (he : 0 < e)
    (hre : r ≤ e)
    (test : ∀ t : ℝ, -e ≤ t → 0 ≤ r^2 + 2*t*q + (1-2*h)*t^2) :
    |q| ≤ r := by
  rcases hr.eq_or_lt with hz | hp
  · subst r
    have small (t : ℝ) (ht : -e ≤ t) : 0 ≤ 2*t*q + t^2 := by
      linarith only [test t ht, mul_nonneg hh (sq_nonneg t)]
    have z : q = 0 := by
      by_cases hl : q ≤ e
      · have := small (-q) (by linarith only [hl])
        nlinarith only [this]
      · have := small (-e) (by linarith only)
        nlinarith only [this, mul_pos he (sub_pos.mpr (lt_of_not_ge hl))]
    rw [z,abs_zero]
  · have hn := mul_nonneg hh (sq_nonneg r)
    apply abs_le.mpr
    constructor
    · apply le_of_mul_le_mul_left _ hp
      linarith only [test r (by linarith only [he,hr]), hn]
    · apply le_of_mul_le_mul_left _ hp
      linarith only [test (-r) (by linarith only [hre]), hn]

variable {a b c h k μ ν r : ℝ}

/-- The exact error around the shorter limiting length, in cleared form. -/
theorem short_transfer (hf : feasible a b c h k) (hk : 0 ≤ k)
    (hμ : 0 < μ) (hν : 0 ≤ ν) (hs : 2*μ+ν=1)
    (hr : 0 ≤ r) (he : r ≤ μ) (hg : gap a b c h k μ μ ν = r^2) :
    |4*μ*ν*b-ν+2*μ^2*(h-k)+r^2| ≤ 2*μ*r := by
  let q := 2*μ+ν-2*(μ*(a+k)+ν*c)
  have hq : |q| ≤ r := by
    apply perturbation q k r μ hk hr hμ he
    intro t ht
    calc
      0 ≤ gap a b c h k μ (μ+t) ν := hf _ _ _ hμ.le (by linarith only [ht]) hν
      _ = r^2 + 2*t*q + (1-2*k)*t^2 := by
        rw [← hg]
        unfold gap q
        ring
  have H : 4*μ*ν*b-ν+2*μ^2*(h-k)+r^2 = 2*μ*q := by
    rw [← hg]
    unfold gap q
    linarith only [congrArg (fun x : ℝ => x*ν) hs]
  rw [H,abs_mul,abs_of_pos (show 0 < 2*μ by positivity)]
  exact mul_le_mul_of_nonneg_left hq (by positivity)

/-- The corresponding inequality for the long distance. -/
theorem long_transfer (hf : feasible a b c h k)
    (hμ : 0 ≤ μ) (hν : 0 < ν) (hr : 0 ≤ r) (he : r ≤ ν)
    (hg : gap a b c h k μ μ ν = r^2) :
    |4*μ^2*(a-1)+ν^2+2*μ^2*(h+k)+r^2| ≤ 2*ν*r := by
  let q := 2*μ+ν-2*μ*(b+c)
  have hq : |q| ≤ r := by
    apply perturbation q 0 r ν le_rfl hr hν he
    intro t ht
    calc
      0 ≤ gap a b c h k μ μ (ν+t) := hf _ _ _ hμ hμ (by linarith only [ht])
      _ = r^2 + 2*t*q + (1-2*0)*t^2 := by
        rw [← hg]
        unfold gap q
        ring
  have H : 4*μ^2*(a-1)+ν^2+2*μ^2*(h+k)+r^2 = 2*ν*q := by
    rw [← hg]
    unfold gap q
    ring
  rw [H,abs_mul,abs_of_pos (show 0 < 2*ν by positivity)]
  exact mul_le_mul_of_nonneg_left hq (by positivity)

end OddCycle.Stability

#print axioms OddCycle.Stability.perturbation
#print axioms OddCycle.Stability.short_transfer
#print axioms OddCycle.Stability.long_transfer
