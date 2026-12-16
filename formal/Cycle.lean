import StripData
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Cyclic statements for odd polygons

We index a polygon by Fin n with its usual addition modulo n. Convex boundary
order is expressed by half-plane cuts. It allows zero sides and a segment
traversed once in each direction. No strictness or distinctness is required.
-/
open Finset
open scoped Fin.NatCast
noncomputable section
namespace OddCycle
abbrev Plane := EuclideanSpace ℝ (Fin 2)

variable {n : ℕ} [NeZero n]

/-- A cyclic interval specified by a starting index and its cardinality. -/
def Run (s : Set (Fin n)) : Prop :=
  ∃ a : Fin n, ∃ k : ℕ, k ≤ n ∧ ∀ i : Fin n, i ∈ s ↔ (i-a).val < k

/-- Each open half-plane cuts a single cyclic interval of the vertex list. -/
def BoundaryOrder (p : Fin n → Plane) : Prop :=
  ∀ (X : Plane →ₗ[ℝ] ℝ) (c : ℝ), Run {i | c < X (p i)}

section Metric
variable {E : Type*} [PseudoMetricSpace E]

def walk (p : Fin n → E) (i : Fin n) (k : ℕ) : E := p (i + (k : Fin n))

def length (p : Fin n → E) (i : Fin n) : ℝ := dist (p i) (p (i+1))

def perimeter (p : Fin n → E) : ℝ := ∑ i, length p i

def total (p : Fin n → E) : ℝ := (∑ i, ∑ j, dist (p i) (p j)) / 2

def row (p : Fin n → E) (k : Fin n) : ℝ := ∑ j, dist (p k) (p j)

def score (m : ℕ) (p : Fin n → E) (k : Fin n) : ℝ :=
  (m:ℝ)^2 * perimeter p - total p - ((m:ℝ)-1) * row p k

/-- Tomar's exceptional class H_m in (26). -/
def Hard (m : ℕ) (p : Fin n → E) : Prop :=
  (n:ℝ) * (m:ℝ)^2 * perimeter p < (4*(m:ℝ)-1) * total p

/-- Far vertices p(i),…,p(i+m−1) with cap endpoints p(i+m),p(i−1). -/
def splitEnergy (m : ℕ) (p : Fin n → E) (i : Fin n) : ℝ :=
  Balanced.energy m (walk p i) (p (i + (m:Fin n))) (p (i-1))

def splitTest (m : ℕ) (p : Fin n → E) (i : Fin n) : ℝ :=
  Balanced.lowerSum m (walk p i) (p (i + (m:Fin n))) (p (i-1))

end Metric

/-- A finite strengthening of Tomar 10.6 above a specified threshold. -/
def SplitFrom (m₀ : ℕ) : Prop :=
  ∀ (m n : ℕ) [NeZero n], m₀ ≤ m → n = 2*m+1 → ∀ p : Fin n → Plane,
    BoundaryOrder p → Hard m p → ∃ i : Fin n, 0 ≤ splitTest m p i ∧ 0 ≤ splitEnergy m p i

/-- MAX(m), the exact geometric hypothesis of Tomar Prop. 10.4. -/
def MaxFrom (m₀ : ℕ) : Prop :=
  ∀ (m n : ℕ) [NeZero n], m₀ ≤ m → n = 2*m+1 → ∀ p : Fin n → Plane,
    BoundaryOrder p → ∃ k : Fin n, 0 ≤ score m p k

/-- A strong formulation of (25) with an explicit probability witness. -/
def MassFrom (m₀ : ℕ) : Prop :=
  ∀ (m n : ℕ) [NeZero n], m₀ ≤ m → n = 2*m+1 → ∀ p : Fin n → Plane,
    BoundaryOrder p → ∃ mass : Fin n → ℝ, (∀ i, 0 ≤ mass i) ∧ ∑ i, mass i = 1 ∧
      total p - perimeter p ≤
        (((m:ℝ)-1)*(2*(m:ℝ)+3)^2 / (4*((m:ℝ)+1))) *
        (2 * ∑ i, ∑ j, mass i * mass j * dist (p i) (p j))

/-- Circular index distance as a natural number. -/
def sep (i j : Fin n) : ℕ := min (j-i).val (i-j).val

/-- Displacement from perfectly opposite indices. -/
def gap (i j : Fin n) : ℝ := (n:ℝ)/2 - (sep i j : ℝ)

end OddCycle
