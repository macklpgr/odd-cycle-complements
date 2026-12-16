import Average

/-! # Compact quadratic certificate for the directional inequality -/
noncomputable section
namespace OddCycle.Support

def lam (r : ℝ) := (20+17*r)/7
def intercept (r : ℝ) := (5+r)/8
def a (r s : ℝ) := 40/41 + s*(1/10 + r/5)
def d (r s o : ℝ) := s*o*(1/4+r)
def q (r s o : ℝ) := 73/41 + s*(1+o)*(r+9/41)

def pol (A D Q L C x t : ℝ) := (A + D*x)*t + L*x^2 - Q*x - C
def cross (A D Q L C x t y u : ℝ) :=
  (A+D*x)*u + (A+D*y)*t + 2*L*x*y - Q*(x+y) - 2*C

/-- Quadratic nonnegativity on a chord from three rational data. -/
theorem chord_aux (A D Q L C x t y u b : ℝ) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (h₀ : 0 ≤ pol A D Q L C x t) (h₁ : 0 ≤ pol A D Q L C y u)
    (h₂ : 0 ≤ cross A D Q L C x t y u) :
    0 ≤ pol A D Q L C ((1-b)*x+b*y) ((1-b)*t+b*u) := by
  have he : pol A D Q L C ((1-b)*x+b*y) ((1-b)*t+b*u) =
      (1-b)^2 * pol A D Q L C x t + b^2 * pol A D Q L C y u +
      (1-b)*b * cross A D Q L C x t y u := by
    unfold pol cross
    ring
  rw [he]
  exact add_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) h₀)
    (mul_nonneg (sq_nonneg _) h₁)) (mul_nonneg (mul_nonneg (sub_nonneg.mpr hb') hb) h₂)

def bound (A D L : ℝ) := L - 5/9*(A + 3/5*max D 0)

structure Row (A D Q L C : ℝ) : Prop where
  start : 0 < A-C
  pa : 0 ≤ A
  pd : 0 ≤ A+D
  discr : (Q-D)^2 ≤ 4*(A-C)*bound A D L
  pt1 : 0 ≤ pol A D Q L C (3/5) (4/5)
  pt2 : 0 ≤ pol A D Q L C (4/5) (3/5)
  pt3 : 0 ≤ pol A D Q L C 1 0
  cr1 : 0 ≤ cross A D Q L C (3/5) (4/5) (4/5) (3/5)
  cr2 : 0 ≤ cross A D Q L C (4/5) (3/5) 1 0

theorem Row.quad {A D Q L C : ℝ} (h : Row A D Q L C) (x : ℝ) :
    0 ≤ A-C-(Q-D)*x+bound A D L*x^2 := by
  apply le_of_mul_le_mul_left _ (show 0 < 4*(A-C) by linarith only [h.start])
  linarith only [mul_le_mul_of_nonneg_right h.discr (sq_nonneg x),
    sq_nonneg (2*(A-C) - (Q-D)*x)]

theorem Row.circle {A D Q L C x t : ℝ} (h : Row A D Q L C)
    (hx : 0 ≤ x) (ht : 0 ≤ t) (hc : t^2+x^2=1) : 0 ≤ pol A D Q L C x t := by
  have hx' : x ≤ 1 := by nlinarith only [hc,sq_nonneg t,hx]
  have ha : 0 ≤ A + D*x := by
    linarith only [mul_nonneg h.pa (sub_nonneg.mpr hx'),mul_nonneg h.pd hx]
  have hmono (u : ℝ) (hu : u ≤ t) (hp : 0 ≤ pol A D Q L C x u) :
      0 ≤ pol A D Q L C x t := by
    unfold pol at *
    linarith only [hp,mul_le_mul_of_nonneg_left hu ha]
  rcases le_total x (3/5) with h₁|h₁
  · have ht₁ : 4/5 ≤ t := by nlinarith only [hc,ht,hx,h₁]
    have ht₂ : 1 - (5/9)*x^2 ≤ t := by
      have ht' : t ≤ 1 := by nlinarith only [hc,sq_nonneg x,ht]
      linarith only [hc,mul_nonneg (sub_nonneg.mpr ht₁) (sub_nonneg.mpr ht')]
    apply hmono _ ht₂
    have hdx : D*x ≤ (3/5)*max D 0 := by
      rw [mul_comm (3/5:ℝ)]
      exact mul_le_mul (le_max_left _ _) h₁ hx (le_max_right _ _)
    have hq := h.quad x
    unfold bound at hq
    unfold pol
    linarith only [hq,mul_le_mul_of_nonneg_right hdx (sq_nonneg x)]
  rcases le_total x (4/5) with h₂|h₂
  · have ht' : 7/5-x ≤ t := by
      apply le_of_sq_le_sq _ ht
      linarith only [hc,mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
    apply hmono _ ht'
    have he := chord_aux _ _ _ _ _ _ _ _ _ (5*x-3) (by linarith only [h₁])
      (by linarith only [h₂]) h.pt1 h.pt2 h.cr1
    convert he using 2 <;> ring
  · have ht' : 3*(1-x) ≤ t := by
      apply le_of_sq_le_sq _ ht
      linarith only [hc,mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr hx')]
    apply hmono _ ht'
    have he := chord_aux _ _ _ _ _ _ _ _ _ (5*x-4) (by linarith only [h₂])
      (by linarith only [hx']) h.pt2 h.pt3 h.cr2
    convert he using 2 <;> ring

set_option maxHeartbeats 1000000 in
theorem row {r s o : ℝ} (hr : r = 1/13 ∨ r = 1/2) (hs : s = 1 ∨ s = -1)
    (ho : o = 1 ∨ o = -1) :
    Row (a r s) (d r s o) (q r s o) (lam r) (intercept r) := by
  rcases hr with rfl|rfl <;> rcases hs with rfl|rfl <;> rcases ho with rfl|rfl <;>
    constructor <;> norm_num [a,d,q,lam,intercept,pol,cross,bound,max_def]

#print axioms Row.circle
#print axioms row
end OddCycle.Support
