import Average

/-!
# The angular density and its second moment

All directions are expressed in principal coordinates. The covariance is
diag(1−η, η). Only elementary sums occur in the three-index argument.
-/
open Finset
noncomputable section
namespace OddCycle

variable {I : Type} [Fintype I]

/-- A probability distribution on centered unit directions, in principal coordinates.
Indices of weight zero need only have norm at most one. -/
structure Axes (p x y : I → ℝ) (η : ℝ) : Prop where
  pos : ∀ i, 0 ≤ p i
  prob : ∑ i, p i = 1
  unit : ∀ i, (x i)^2+(y i)^2 ≤ 1
  mx : avg p x = 0
  my : avg p y = 0
  xx : avg p (fun i => x i ^ 2) = 1-η
  yy : avg p (fun i => y i ^ 2) = η
  xy : avg p (fun i => x i * y i) = 0
  lo : 0 ≤ η
  hi : η ≤ 1/2

def K (x y : I → ℝ) (i j : I) : ℝ := 1 - (x i * x j + y i * y j)

def B (x y : I → ℝ) (η : ℝ) (i j : I) : ℝ :=
  1 + ((1-η) * (x i * x j) + η * (y i * y j))

def det (η : ℝ) : ℝ := η * (1-η)

variable {p x y : I → ℝ} {η : ℝ}

omit [Fintype I] in
theorem K_comm (x y : I → ℝ) (i j : I) : K x y i j = K x y j i := by
  unfold K
  ring

theorem Axes.K_nonneg (h : Axes p x y η) (i j : I) : 0 ≤ K x y i j := by
  unfold K
  linarith only [h.unit i,h.unit j,sq_nonneg (x i-x j),sq_nonneg (y i-y j)]

theorem Axes.K_mass (h : Axes p x y η) : two p (K x y) = 1 := by
  unfold K
  rw [two_sub, two_const p h.prob, two_add, two_outer, two_outer, h.mx, h.my]
  ring

theorem Axes.K_convolution (h : Axes p x y η) (i j : I) :
    avg p (fun k => K x y j k * K x y k i) = B x y η i j := by
  have e : (fun k => K x y j k * K x y k i) = fun k =>
    1 - ((x i + x j)*x k + (y i+y j)*y k) +
    ((x i * x j)*x k^2 + (y i*y j)*y k^2 + (x i*y j+x j*y i)*(x k*y k)) := by
    funext k
    unfold K
    ring
  rw [e, avg_add, avg_sub, avg_const p h.prob, avg_add, avg_add, avg_add,
      avg_smul, avg_smul, avg_smul, avg_smul, avg_smul, h.mx, h.my, h.xx, h.yy, h.xy]
  unfold B
  ring

theorem Axes.KB_mass (h : Axes p x y η) :
    two p (fun i j => K x y i j * B x y η i j) = 3 * det η := by
  have e : (fun i j => K x y i j * B x y η i j) = fun i j =>
    K x y i j + ((1-η)*(x i*x j)+η*(y i*y j)) -
    ((1-η)*(x i^2*x j^2)+η*(y i^2*y j^2)+(x i*y i)*(x j*y j)) := by
    funext i j
    unfold B K
    ring
  rw [e, two_sub, two_add, h.K_mass]
  simp only [two_add, two_smul, two_outer, h.mx, h.my, h.xx, h.yy, h.xy]
  unfold det
  ring

/-- The term discarded from the second moment is a weighted sum of squares. -/
theorem Axes.discard (h : Axes p x y η) (f : I → ℝ) :
    0 ≤ two p (fun i j => f i*f j*((1-η)*(x i*x j)+η*(y i*y j))^2) := by
  have e : (fun i j => f i*f j*((1-η)*(x i*x j)+η*(y i*y j))^2) =
    fun i j => (1-η)^2*((f i*x i^2)*(f j*x j^2)) +
      η^2*((f i*y i^2)*(f j*y j^2)) +
      (2*η*(1-η))*((f i*x i*y i)*(f j*x j*y j)) := by
    funext i j
    ring
  rw [e, two_add, two_add, two_smul, two_smul, two_smul, two_outer, two_outer, two_outer]
  have h₁ : 0 ≤ 1-η := by linarith only [h.hi]
  have h₀ := h.lo
  simp only [← sq]
  positivity

theorem Axes.KB_second (h : Axes p x y η) :
    two p (fun i j => K x y i j * B x y η i j ^ 2) ≤ 2 * det η * (1+det η) := by
  let c := fun i j => (1-η)*(x i*x j)+η*(y i*y j)
  have e : (fun i j => K x y i j * B x y η i j ^ 2) = fun i j =>
    2 * (K x y i j * B x y η i j) - K x y i j +
    ((1-η)^2*(x i^2*x j^2) + η^2*(y i^2*y j^2) +
      (2*η*(1-η))*((x i*y i)*(x j*y j))) -
    (x i*x j*c i j^2 + y i*y j*c i j^2) := by
    funext i j
    dsimp only [B, K, c]
    ring
  rw [e,two_sub,two_add,two_sub,two_smul,h.KB_mass,h.K_mass,
    two_add,two_add,two_smul,two_smul,two_smul,two_outer,two_outer,two_outer,
    h.xx,h.yy,h.xy,two_add]
  unfold det
  dsimp only [c]
  linarith only [h.discard x,h.discard y]

#print axioms Axes.KB_mass
#print axioms Axes.KB_second
end OddCycle
