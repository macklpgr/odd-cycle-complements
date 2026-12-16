import TomarTransfer

/-! # Double sums over two constant arcs and a singleton -/
open Finset
open scoped Fin.NatCast
noncomputable section
namespace OddCycle.Tomar.Rigid
open Transport

variable {m n : ℕ} [NeZero n] {Y : Type*}

def Arcs (m : ℕ) (x : Fin n → Y) (i : Fin n) : Prop :=
  (∀ j : ℕ, j < m → x (i+(j:Fin n)) = x i) ∧
  (∀ j : ℕ, j < m → x (i+(m:Fin n)+(j:Fin n)) = x (i+(m:Fin n)))

def mass (m : ℕ) (w : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j ∈ range m, w (i+(j:Fin n))

def μ (m : ℕ) : ℝ := ((m:ℝ)+1)/(2*(m:ℝ)+3)
def ν (m : ℕ) : ℝ := 1/(2*(m:ℝ)+3)

/-- The two m-blocks receive equal total probability. -/
def OptimalMass (m : ℕ) (i : Fin n) (w : Fin n → ℝ) : Prop :=
  mass m w i = μ m ∧ mass m w (i+(m:Fin n)) = μ m ∧ w (i-1) = ν m

def long (m : ℕ) (σ : ℝ) : ℝ := (2*(m:ℝ)+1)*(2*(m:ℝ)+3)/(4*((m:ℝ)+1)^2)*σ
def short (m : ℕ) (σ : ℝ) : ℝ := (2*(m:ℝ)+3)/(4*((m:ℝ)+1))*σ

def quad (a b c X Y Z : ℝ) := 4*(a*X*Y+b*X*Z+c*Y*Z)

theorem mass_sum (hn : n = 2*m+1) (w : Fin n → ℝ) (i : Fin n) :
    mass m w i + mass m w (i+(m:Fin n)) + w (i-1) = ∑ k, w k := by
  have hb := block_sum m hn w i
  rw [sum_range_succ, last_index m hn, ← add_assoc] at hb
  exact hb

theorem Arcs.sum (hn : n = 2*m+1) {x : Fin n → Y} {i : Fin n} (hx : Arcs m x i)
    (w : Fin n → ℝ) (H : Y → ℝ) :
    ∑ j, w j * H (x j) =
      mass m w i * H (x i) + mass m w (i+(m:Fin n)) * H (x (i+(m:Fin n))) +
      w (i-1) * H (x (i-1)) := by
  rw [← mass_sum hn _ i, mass, mass, mass, mass, sum_mul, sum_mul]
  refine congrArg (fun z => z + w (i-1)*H (x (i-1))) (congrArg₂ (· + ·) ?_ ?_)
  · exact sum_congr rfl fun j hj => congrArg (fun y => w (i+(j:Fin n))*H y)
      (hx.1 j (mem_range.mp hj))
  · exact sum_congr rfl fun j hj => congrArg (fun y => w (i+(m:Fin n)+(j:Fin n))*H y)
      (hx.2 j (mem_range.mp hj))

variable [MetricSpace Y]

def distances (x : Fin n → Y) : Fin n → Fin n → ℝ := fun i j => dist (x i) (x j)

def objective (x : Fin n → Y) (w : Fin n → ℝ) : ℝ :=
  2*∑ i, ∑ j, w i * w j * dist (x i) (x j)

/-- Two consecutive constant m-arcs, with a singleton immediately before them. -/
def Extremal (m : ℕ) (x : Fin n → Y) (i : Fin n) (σ : ℝ) : Prop :=
  Arcs m x i ∧
  dist (x i) (x (i+(m:Fin n))) = long m σ ∧
  dist (x i) (x (i-1)) = short m σ ∧
  dist (x (i+(m:Fin n))) (x (i-1)) = short m σ

variable {x : Fin n → Y} {i : Fin n}

theorem Arcs.quadratic (hn : n = 2*m+1) (hx : Arcs m x i) (w : Fin n → ℝ) :
    objective x w =
      quad (dist (x i) (x (i+(m:Fin n)))) (dist (x i) (x (i-1)))
      (dist (x (i+(m:Fin n))) (x (i-1))) (mass m w i) (mass m w (i+(m:Fin n))) (w (i-1)) := by
  let H := fun y : Y => ∑ j, w j * dist y (x j)
  have ho : objective x w = 2*∑ j, w j * H (x j) := by
    simp only [objective,H,mul_sum,mul_assoc]
  have hH (y : Y) : H y = mass m w i * dist y (x i) +
      mass m w (i+(m:Fin n)) * dist y (x (i+(m:Fin n))) +
      w (i-1) * dist y (x (i-1)) := hx.sum hn w (dist y)
  rw [ho, hx.sum hn w H, hH, hH, hH, dist_self, dist_self, dist_self,
    dist_comm (x (i+(m:Fin n))) (x i), dist_comm (x (i-1)) (x i),
    dist_comm (x (i-1)) (x (i+(m:Fin n))), quad]
  ring

theorem Arcs.pairs (hn : n = 2*m+1) (hx : Arcs m x i) :
    total x = (m:ℝ)^2*dist (x i) (x (i+(m:Fin n))) +
      (m:ℝ)*(dist (x i) (x (i-1)) + dist (x (i+(m:Fin n))) (x (i-1))) := by
  have ht := hx.quadratic hn (fun _ => 1)
  simp only [objective, quad, mass, sum_const, card_range, nsmul_eq_mul, one_mul, mul_one] at ht
  unfold total
  linarith only [ht]

private theorem arc_length (hm : 0 < m) (f : ℕ → Y) (a : Y) (hf : ∀ j < m, f j = a) :
    Balanced.along (m-1) f = 0 ∧ Balanced.along m f = dist a (f m) := by
  have h₀ : Balanced.along (m-1) f = 0 := by
    apply sum_eq_zero
    intro j hj
    have := mem_range.mp hj
    rw [Balanced.edge, hf j (by omega), hf (j+1) (by omega), dist_self]
  have h := sum_range_succ (Balanced.edge f) (m-1)
  rw [Nat.sub_add_cancel hm, Balanced.edge, Nat.sub_add_cancel hm, hf (m-1) (by omega)] at h
  exact ⟨h₀,h.trans (by rw [show (∑ j ∈ range (m-1), Balanced.edge f j) = 0 from h₀, zero_add])⟩

theorem Arcs.sides_length (hm : 0 < m) (hn : n = 2*m+1) (hx : Arcs m x i) :
    perimeter x = dist (x i) (x (i+(m:Fin n))) + dist (x i) (x (i-1)) +
      dist (x (i+(m:Fin n))) (x (i-1)) := by
  have h₁ := (arc_length hm (walk x i) (x i) hx.1).1
  have h₂ := (arc_length hm (capPath m x i) (x (i+(m:Fin n))) hx.2).2
  have h₃ : walk x i (m-1) = x i := hx.1 _ (by omega)
  have h₄ : walk x i 0 = x i := hx.1 0 hm
  rw [← block_perimeter m hm hn x i, Balanced.perimeter, h₁, h₂, h₃, h₄, cap_first,
    cap_last m hn]
  ring

theorem Arcs.complement (hm : 0 < m) (hn : n = 2*m+1) (hx : Arcs m x i) :
    total x - perimeter x = ((m:ℝ)^2-1)*dist (x i) (x (i+(m:Fin n))) +
      ((m:ℝ)-1)*(dist (x i) (x (i-1)) + dist (x (i+(m:Fin n))) (x (i-1))) := by
  rw [hx.pairs hn, hx.sides_length hm hn]
  ring

#print axioms Arcs.quadratic
#print axioms Arcs.complement
end OddCycle.Tomar.Rigid
