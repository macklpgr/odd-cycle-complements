import Chains

/-!
# A split and its finite measurements

Tomar, *Euclidean prices for tensors and graphs*, v5, pp. 55–57.
Ordering here is zero-based. The far vertices f₀,…,f_{m−1} precede the cap
q₀,…,q_m. The two sides omitted by the open paths are f_{m−1}q₀ and q_m f₀.
-/
open Finset
noncomputable section
namespace Balanced

section Metric
variable {X : Type*} [PseudoMetricSpace X]

def perimeter (m : ℕ) (f q : ℕ → X) : ℝ :=
  along (m-1) f + dist (f (m-1)) (q 0) + along m q + dist (f 0) (q m)

/-- Each unordered pair appears once, including cross pairs between the two blocks. -/
def totalPairs (m : ℕ) (f q : ℕ → X) : ℝ :=
  pairs m f + pairs (m+1) q + ∑ i ∈ range m, radial (m+1) q (f i)

def rowSum (m : ℕ) (f q : ℕ → X) (z : X) : ℝ :=
  radial m f z + radial (m+1) q z

/-- Tomar's F, using the all-pairs identity D = S + E_d. -/
def score (m : ℕ) (f q : ℕ → X) (z : X) : ℝ :=
  (m:ℝ)^2 * perimeter m f q - totalPairs m f q - ((m:ℝ)-1) * rowSum m f q z

/-- Score on the polygon with every far vertex moved to x. -/
def collapsed (m : ℕ) (q : ℕ → X) (x z : X) : ℝ :=
  score m (fun _ => x) q z

def toPoint (p : ℕ → X) (u : X) (i : ℕ) : ℝ := dist (p i) u

def imbalance (f : ℕ → X) (u v : X) (i : ℕ) : ℝ :=
  toPoint f u i - toPoint f v i

/-- Common increment of the endpoint scores relative to their collapsed averages. -/
def common (m : ℕ) (f : ℕ → X) (u v : X) : ℝ :=
  (m:ℝ)^2 * (along (m-1) f + dist (f (m-1)) u + dist (f 0) v) -
    (m:ℝ) * (radial m f u + radial m f v) - pairs m f

end Metric

/-- Tomar's group A includes ties. B is strictly positive. -/
def cross (s t : ℝ) : ℝ := if s ≤ 0 ∧ 0 < t then t - s else 0

def crossingSum (m : ℕ) (h : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range m, ∑ j ∈ range m, cross (h i) (h j)

def beta (m : ℕ) : ℝ := ((m:ℝ)-1)/m

/-- Finite counterpart of E_bal, with the line integral I/2 replaced by the
explicit distance expression 'common'. The Crofton identification is separate. -/
def energy {X : Type*} [PseudoMetricSpace X] (m : ℕ) (f : ℕ → X) (u v : X) : ℝ :=
  common m f u v - beta m * crossingSum m (imbalance f u v)

/-- Finite lower bound contributed by the oriented edge x to y. -/
def edgeGain {X : Type*} [PseudoMetricSpace X] (x y u v : X) (a b β : ℝ) : ℝ :=
  let du := dist y u - dist x u
  let dv := dist y v - dist x v
  ((a+b)^2 - a*b) * dist x y + (a+b) * (a*du - b*dv) - β*a*b*|du-dv|

def lowerSum {X : Type*} [PseudoMetricSpace X] (m : ℕ) (f : ℕ → X) (u v : X) : ℝ :=
  ∑ i ∈ range (m-1), edgeGain (f i) (f (i+1)) u v ((i:ℝ)+1) ((m:ℝ)-(i+1)) (beta m)

section Inner
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def onEdge (x y : E) (t : ℝ) : E := x + t • (y-x)

/-- The angle condition is imposed throughout the open edge. Coincidences with
either cap endpoint may be ignored. Repeated far points are allowed. -/
def seesSixty (x y u v : E) : Prop :=
  ∀ t ∈ Set.Ioo (0:ℝ) 1, onEdge x y t ≠ u → onEdge x y t ≠ v →
    InnerProductGeometry.angle (onEdge x y t - u) (onEdge x y t - v) ≤ Real.pi / 3

def farSixty (m : ℕ) (f : ℕ → E) (u v : E) : Prop :=
  ∀ i ∈ range (m-1), seesSixty (f i) (f (i+1)) u v

/-- Intended full finite statement. -/
def SplitTheorem (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Prop :=
  ∀ (m : ℕ) (f q : ℕ → E), 2 ≤ m →
    lowerSum m f (q 0) (q m) ≤ energy m f (q 0) (q m) ∧
    energy m f (q 0) (q m) ≤ max (score m f q (q 0)) (score m f q (q m)) ∧
    (farSixty m f (q 0) (q m) → 0 ≤ lowerSum m f (q 0) (q m))

end Inner
end Balanced
