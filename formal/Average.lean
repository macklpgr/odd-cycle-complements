import Cycle

/-!
# Finite real averages

Keeping the weights explicit avoids measure-theoretic prerequisites. A pair
average below is with independent indices, before multiplying by any density.
-/
open Finset
noncomputable section
namespace OddCycle

variable {I : Type} [Fintype I]

def avg (p f : I → ℝ) : ℝ := ∑ i, p i * f i

def two (p : I → ℝ) (F : I → I → ℝ) : ℝ := avg p (fun i => avg p (F i))

def three (p : I → ℝ) (F : I → I → I → ℝ) : ℝ := avg p (fun i => two p (F i))

theorem avg_add (p f g : I → ℝ) :
    avg p (fun i => f i + g i) = avg p f + avg p g := by
  simp only [avg, mul_add, sum_add_distrib]

theorem avg_sub (p f g : I → ℝ) :
    avg p (fun i => f i - g i) = avg p f - avg p g := by
  simp only [avg, mul_sub, sum_sub_distrib]

theorem avg_smul (p : I → ℝ) (a : ℝ) (f : I → ℝ) :
    avg p (fun i => a * f i) = a * avg p f := by
  simp only [avg, mul_sum]
  exact sum_congr rfl (fun _ _ => by ring)

theorem avg_right (p : I → ℝ) (f : I → ℝ) (a : ℝ) :
    avg p (fun i => f i * a) = avg p f * a := by
  simp only [avg, sum_mul, mul_assoc]

theorem avg_const (p : I → ℝ) (hp : ∑ i, p i = 1) (a : ℝ) :
    avg p (fun _ => a) = a := by
  rw [avg, ← sum_mul, hp, one_mul]

theorem avg_mono {p : I → ℝ} (hp : ∀ i, 0 ≤ p i)
    {f g : I → ℝ} (h : ∀ i, f i ≤ g i) : avg p f ≤ avg p g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hp i)

theorem two_mono {p : I → ℝ} (hp : ∀ i, 0 ≤ p i)
    {F G : I → I → ℝ} (h : ∀ i j, F i j ≤ G i j) : two p F ≤ two p G :=
  avg_mono hp fun i => avg_mono hp (h i)

theorem three_mono {p : I → ℝ} (hp : ∀ i, 0 ≤ p i)
    {F G : I → I → I → ℝ} (h : ∀ i j k, F i j k ≤ G i j k) : three p F ≤ three p G :=
  avg_mono hp fun i => two_mono hp (h i)

theorem avg_comm (p : I → ℝ) (F : I → I → ℝ) :
    avg p (fun i => avg p (fun j => F i j)) = avg p (fun j => avg p (fun i => F i j)) := by
  simp only [avg, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem two_add (p : I → ℝ) (F G : I → I → ℝ) :
    two p (fun i j => F i j + G i j) = two p F + two p G := by
  simp only [two, avg_add]

theorem two_sub (p : I → ℝ) (F G : I → I → ℝ) :
    two p (fun i j => F i j - G i j) = two p F - two p G := by
  simp only [two, avg_sub]

theorem two_smul (p : I → ℝ) (a : ℝ) (F : I → I → ℝ) :
    two p (fun i j => a * F i j) = a * two p F := by
  simp only [two, avg_smul]

theorem two_outer (p f g : I → ℝ) :
    two p (fun i j => f i * g j) = avg p f * avg p g := by
  simp only [two, avg_smul, avg_right]

theorem two_const (p : I → ℝ) (hp : ∑ i, p i = 1) (a : ℝ) :
    two p (fun _ _ => a) = a := by
  simp only [two, avg_const p hp]

theorem three_cycle (p : I → ℝ) (F : I → I → I → ℝ) :
    three p (fun i j k => F j k i) = three p F := by
  unfold three two
  rw [avg_comm p (fun i j => avg p (fun k => F j k i))]
  exact congrArg (avg p) (funext fun i => avg_comm p (fun j k => F i k j))

theorem three_add (p : I → ℝ) (F G : I → I → I → ℝ) :
    three p (fun i j k => F i j k + G i j k) = three p F + three p G := by
  simp only [three, two_add, avg_add]

theorem three_smul (p : I → ℝ) (a : ℝ) (F : I → I → I → ℝ) :
    three p (fun i j k => a * F i j k) = a * three p F := by
  simp only [three, two_smul, avg_smul]

/-- Cauchy–Schwarz in polynomial form with arbitrary nonnegative weights. -/
theorem avg_cs (p f g : I → ℝ) (hp : ∀ i, 0 ≤ p i) :
    avg p (fun i => f i * g i) ^ 2 ≤
    avg p (fun i => f i ^ 2) * avg p (fun i => g i ^ 2) := by
  have hc := sum_mul_sq_le_sq_mul_sq (univ : Finset I) (fun i => √(p i) * f i)
    (fun i => √(p i) * g i)
  have he (i : I) : √(p i) * f i * (√(p i) * g i) = p i * (f i * g i) := by
    rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (hp i)]
  simp only [he, mul_pow, Real.sq_sqrt (hp _)] at hc
  exact hc

theorem two_cs (p : I → ℝ) (K f g : I → I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hK : ∀ i j, 0 ≤ K i j) :
    two p (fun i j => K i j * (f i j * g i j)) ^ 2 ≤
    two p (fun i j => K i j * f i j ^ 2) * two p (fun i j => K i j * g i j ^ 2) := by
  have hc := avg_cs (fun a : I × I => p a.1 * (p a.2 * K a.1 a.2))
    (fun a => f a.1 a.2) (fun a => g a.1 a.2)
    (fun a => mul_nonneg (hp _) (mul_nonneg (hp _) (hK _ _)))
  simp only [avg, Fintype.sum_prod_type, mul_assoc, mul_sum] at hc
  simp only [two, avg, mul_sum]
  exact hc

end OddCycle
