import Directions

/-! # First angular moments against two orthogonal coordinates -/
open Finset
noncomputable section
namespace OddCycle
section
variable {I : Type} [Fintype I] {p x y : I → ℝ} {η : ℝ}

def corr (p x f : I → ℝ) := avg p (fun i => x i * f i)

def power (p x f g : I → ℝ) := corr p x f ^ 2 + corr p x g ^ 2

theorem Axes.projection (h : Axes p x y η) (f : I → ℝ) :
    η * corr p x f ^ 2 + (1-η) * corr p y f ^ 2 ≤
    η*(1-η)*avg p (fun i => f i ^ 2) := by
  let a := corr p x f
  let b := corr p y f
  let L := η*a^2+(1-η)*b^2
  let z := fun i => (η*a)*x i+((1-η)*b)*y i
  have h₁ : avg p (fun i => z i * f i) = L := by
    have he : (fun i => z i * f i) = fun i =>
        (η*a)*(x i*f i) + ((1-η)*b)*(y i*f i) := by
      funext i; dsimp only [z]; ring
    rw [he,avg_add,avg_smul,avg_smul]
    dsimp only [L,a,b,corr]
    ring
  have h₂ : avg p (fun i => z i ^ 2) = η*(1-η)*L := by
    have he : (fun i => z i ^ 2) = fun i =>
        (η*a)^2*x i^2+((1-η)*b)^2*y i^2+(2*(η*a)*((1-η)*b))*(x i*y i) := by
      funext i; dsimp only [z]; ring
    rw [he,avg_add,avg_add,avg_smul,avg_smul,avg_smul,h.xx,h.yy,h.xy]
    dsimp only [L]
    ring
  have hc := avg_cs p z f h.pos
  rw [h₁,h₂] at hc
  change L ≤ _
  by_cases hl : 0 < L
  · apply le_of_mul_le_mul_left _ hl
    linarith only [hc]
  · exact (le_of_not_gt hl).trans (mul_nonneg (mul_nonneg h.lo (by linarith only [h.hi]))
      (sum_nonneg (s := univ) fun i _ => mul_nonneg (h.pos i) (sq_nonneg (f i))))

theorem kernel_corr (p x y : I → ℝ) (f : I → ℝ) :
    two p (fun i j => K x y i j * (f i * f j)) =
      avg p f ^ 2 - (corr p x f ^ 2 + corr p y f ^ 2) := by
  have he : (fun i j => K x y i j * (f i * f j)) = fun i j =>
    f i * f j - ((x i*f i)*(x j*f j)+(y i*f i)*(y j*f j)) := by
    funext i j; unfold K; ring
  rw [he,two_sub,two_add,two_outer,two_outer,two_outer]
  unfold corr
  ring

theorem Axes.bessel (h : Axes p x y η) (f g : I → ℝ)
    (hu : ∀ i, f i ^ 2 + g i ^ 2 = 1) (ε : ℝ)
    (he : two p (fun i j => K x y i j * (1 + (f i*f j+g i*g j))) ≤ ε) :
    (1-η)*(1-η-ε) ≤ (1-2*η) * power p x f g := by
  have hm : avg p (fun i => f i ^ 2) + avg p (fun i => g i ^ 2) = 1 := by
    rw [← avg_add]
    simp only [hu,avg_const p h.prob]
  have hl : η * power p x f g + (1-η) * power p y f g ≤ η*(1-η) := by
    unfold power
    linarith only [h.projection f, h.projection g, congrArg (fun t => η*(1-η)*t) hm]
  have ht : 1 - ε ≤ power p x f g + power p y f g := by
    have ha : (fun i j => K x y i j * (1 + (f i*f j+g i*g j))) =
        fun i j => K x y i j + (K x y i j * (f i*f j) + K x y i j * (g i*g j)) := by
      funext i j; ring
    rw [ha,two_add,two_add,h.K_mass,kernel_corr p x y f,kernel_corr p x y g] at he
    unfold power
    linarith only [he,sq_nonneg (avg p f),sq_nonneg (avg p g)]
  linarith only [hl,mul_le_mul_of_nonneg_left ht (show 0 ≤ 1-η by linarith only [h.hi])]

theorem Axes.width (h : Axes p x y η) :
    avg p (fun i => |x i|) ^ 2 ≤ 1-η ∧ avg p (fun i => |y i|) ^ 2 ≤ η := by
  have aux (g : I → ℝ) :
      avg p (fun i => |g i|) ^ 2 ≤ avg p (fun i => g i ^ 2) := by
    have ht := avg_cs p (fun i => |g i|) (fun _ => 1) h.pos
    simpa only [mul_one,one_pow,sq_abs,avg_const p h.prob] using ht
  exact ⟨(aux x).trans_eq h.xx,(aux y).trans_eq h.yy⟩
end
#print axioms Axes.bessel
end OddCycle
