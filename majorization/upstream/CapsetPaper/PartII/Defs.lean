module

public import CapsetPaper.Tensor.Graph
public import CapsetPaper.Metric.CAT0
public import CapsetPaper.Metric.Library
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Rat.Cast.Order

/-!
# Part II (§8, §10.2): definitions

* `ω x y z` and `L G` — Definition 8.1; `crossWeight G π i j` — the weights `w_ij(π)`.
* `maxcut G` — the largest number of edges across a cut.
* `probVec V`, `Cq d` — `C(d) = 2 max_λ ∑_{u,v} λ_u λ_v d(u,v)` (the paper's `\Cq`).
* `edgeSum G d` — `∑_{e∈E} d(e)`.
* `IsPseudometric`, `IsPtolemaic` (Ptolemy's inequality (20)), `IsCAT0Config` (induced by a
  configuration in a CAT(0) space).
* `kappa G`, `kappaP G`, `kappaM G` — `κ(G)`, `κ_P(G)`, `κ_m(G)`.
* `cycleCompl n` — `C̄_n` on `ℤ/n` (as `Fin n`); `Lm m` — `L_m`.
* the ten graphs of Table 5, the graphs `K₃ ⊔ K₂`, `K₃ ⊔ P₃`, `paw ⊔ K₂` of Corollary 8.7, and
  `K₁ ∨ (K₄ ⊔ K₂)` of Theorem 8.15, with the vertex labels of the paper / ancillary files.
* `metricStar k ℓ` (metric star with `k` legs of length `ℓ`) and the configuration of
  Theorem 8.15 in the `ℓ₂` product `WithLp 2 (T₄ × T₃)`.
* `IsConvexPolygon`, `Fk` — the convex polygons and the forms `F_k` of §10.2.
* `LPVar`, `LPRow` and the row families (R1)–(R4) of Definition 8.13.

Form notes.  `Fin n` stands for `ℤ/n` (cyclic successor `finRotate n`).  Suprema and maxima
over infinite sets are `sSup` in `ℝ`; they are attained or bounded where the paper uses them
(this is part of the proofs, not of the definitions).
-/

@[expose] public section

namespace CapsetPaper.PartII

open Finset

/-! ### Definition 8.1 -/

/-- **`ω(x,y,z)`** (Definition 8.1): for `x, y, z ≥ 0` let `a ≥ b ≥ c` be their values in
decreasing order; `ω = (xy+yz+zx)²/(4xyz)` if `(a+b)c > ab`, and `ω = a + b` otherwise.  Here
`a = max`, `c = min` and `b = x + y + z - a - c` is the middle value. -/
noncomputable def ω (x y z : ℝ) : ℝ :=
  let a := max x (max y z)
  let c := min x (min y z)
  let b := x + y + z - a - c
  if (a + b) * c > a * b then (x * y + y * z + z * x) ^ 2 / (4 * x * y * z) else a + b

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The weight `w_ij(π)` (Definition 8.1): the number of edges of `G` between `π⁻¹(i)` and
`π⁻¹(j)` (`i ≠ j`), i.e. the edges `e` with `π(e) = {i, j}`. -/
def crossWeight (G : SimpleGraph V) [DecidableRel G.Adj] (π : V → Fin 3) (i j : Fin 3) : ℕ :=
  (G.edgeFinset.filter (fun e => e.map π = s(i, j))).card

/-- **`L(G)`** (Definition 8.1): `L(G) = max_π ω(w₁₂(π), w₁₃(π), w₂₃(π))` over all maps
`π : V → {1,2,3}` (here `Fin 3 = {0,1,2}`). -/
noncomputable def L (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun π : V → Fin 3 => ω (crossWeight G π 0 1) (crossWeight G π 0 2) (crossWeight G π 1 2))

/-- **`maxcut(G)`** (§8.1): the largest number of edges across a cut `(A, V ∖ A)`. -/
noncomputable def maxcut (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ := by
  classical
  exact Finset.univ.sup fun A : Finset V =>
    (G.edgeFinset.filter (fun e => ∃ u ∈ A, ∃ v ∉ A, e = s(u, v))).card

/-! ### `C(d)`, edge sums, pseudometrics, configurations, `κ` -/

/-- The probability vectors on `V`. -/
def probVec (V : Type) [Fintype V] : Set (V → ℝ) := {w | (∀ v, 0 ≤ w v) ∧ ∑ v, w v = 1}

/-- **`C(d)`** (§8.1, written `\Cq` in the paper): `C(d) = 2 max_λ ∑_{u,v∈V} λ_u λ_v d(u,v)`, the
maximum over the probability vectors `λ` on `V` (sum over ordered pairs).  (`sSup` of the set
of values; the maximum is attained since the simplex is compact.) -/
noncomputable def Cq (d : V → V → ℝ) : ℝ :=
  2 * sSup ((fun w : V → ℝ => ∑ u, ∑ v, w u * w v * d u v) '' probVec V)

/-- The **edge sum** `∑_{e∈E} d(e)`.  The value at `e = s(u, v)` is `(d(u,v) + d(v,u))/2`, which is
`d(e)` for every symmetric `d` (pseudometrics); the symmetrization only makes `d(e)` a function
of the unordered pair. -/
noncomputable def edgeSum (G : SimpleGraph V) [DecidableRel G.Adj] (d : V → V → ℝ) : ℝ :=
  ∑ e ∈ G.edgeFinset,
    Sym2.lift ⟨fun u v => (d u v + d v u) / 2, fun u v => by simp only [add_comm]⟩ e

/-- `d` is a **pseudometric** on `X`: `d(x,x) = 0`, symmetric, triangle inequality
(nonnegativity follows). -/
structure IsPseudometric {X : Type*} (d : X → X → ℝ) : Prop where
  self_eq_zero : ∀ x, d x x = 0
  symm : ∀ x y, d x y = d y x
  triangle : ∀ x y z, d x z ≤ d x y + d y z

/-- `d` is **Ptolemaic** (§8.1, (20)): every four points satisfy Ptolemy's inequality
`d(a,b) d(c,e) ≤ d(a,c) d(b,e) + d(a,e) d(b,c)` for each of their three pairings (all orderings of
all quadruples, repetitions allowed; repeated points give trivial instances). -/
def IsPtolemaic {X : Type*} (d : X → X → ℝ) : Prop :=
  ∀ a b c e : X, d a b * d c e ≤ d a c * d b e + d a e * d b c

/-- `d` is **induced by a configuration in a CAT(0) space** (§8.1): `d(u,v) = d_Y(x(u), x(v))`
for a map `x : V → Y` (not necessarily injective) into a CAT(0) space `Y` (`Geom.IsCAT0`).
(Form note: `Y` ranges over `Type`.) -/
def IsCAT0Config (d : V → V → ℝ) : Prop :=
  ∃ (Y : Type) (_ : MetricSpace Y), Geom.IsCAT0 Y ∧ ∃ x : V → Y, ∀ u v, d u v = dist (x u) (x v)

/-- The supremum of `∑_E d / C(d)` over the nonzero `d` in a class. -/
noncomputable def kappaOver (G : SimpleGraph V) [DecidableRel G.Adj]
    (cls : (V → V → ℝ) → Prop) : ℝ :=
  sSup {r : ℝ | ∃ d : V → V → ℝ, cls d ∧ d ≠ 0 ∧ r = edgeSum G d / Cq d}

/-- **`κ(G)`** (§8.1): the supremum of `∑_{e∈E} d(e)/C(d)` over the nonzero pseudometrics `d` on
`V` induced by configurations in CAT(0) spaces. -/
noncomputable def kappa (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  kappaOver G IsCAT0Config

/-- **`κ_P(G)`** (§8.1): the same supremum over the nonzero Ptolemaic pseudometrics. -/
noncomputable def kappaP (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  kappaOver G (fun d => IsPseudometric d ∧ IsPtolemaic d)

/-- **`κ_m(G)`** (§8.1): the same supremum over all nonzero pseudometrics. -/
noncomputable def kappaM (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  kappaOver G IsPseudometric

/-! ### Odd cycle complements (§8.3) -/

/-- **`C̄_n`** (§8.3): vertex set `ℤ/n` (here `Fin n`), two vertices adjacent when their cyclic
distance is at least `2`, i.e. they are distinct and neither is the cyclic successor
`i ↦ i + 1 mod n` of the other.  (Form note: `SimpleGraph.fromRel` of this symmetric relation.) -/
def cycleCompl (n : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun u v => (u.val + 1) % n ≠ v.val ∧ (v.val + 1) % n ≠ u.val

instance (n : ℕ) : DecidableRel (cycleCompl n).Adj := by
  unfold cycleCompl; infer_instance

/-- `L_m = (m-1)(2m+3)²/(4(m+1))` (§8.3). -/
noncomputable def Lm (m : ℕ) : ℝ := ((m : ℝ) - 1) * (2 * m + 3) ^ 2 / (4 * ((m : ℝ) + 1))

/-! ### Graphs named in §8 (vertex labels as in the paper and `graphs/census6/`) -/

/-- The graph on `Fin n` with the given list of edges. -/
def ofEdges (n : ℕ) (l : List (Fin n × Fin n)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun u v => (u, v) ∈ l

instance (n : ℕ) (l : List (Fin n × Fin n)) : DecidableRel (ofEdges n l).Adj := by
  unfold ofEdges; infer_instance

/-- Table 5, row 1: `C₅`, edges 03, 04, 12, 14, 23. -/
abbrev tabC5 : SimpleGraph (Fin 5) := ofEdges 5 [(0, 3), (0, 4), (1, 2), (1, 4), (2, 3)]
/-- Table 5, row 2: `G₅`, triangle with a pendant path of length 2, edges 01, 04, 12, 13, 23. -/
abbrev tabG5 : SimpleGraph (Fin 5) := ofEdges 5 [(0, 1), (0, 4), (1, 2), (1, 3), (2, 3)]
/-- Table 5, row 3: net, triangle with three pendant edges, edges 01, 02, 05, 12, 14, 23. -/
abbrev tabNet : SimpleGraph (Fin 6) := ofEdges 6 [(0, 1), (0, 2), (0, 5), (1, 2), (1, 4), (2, 3)]
/-- Table 5, row 4: `C₅` with a pendant edge, edges 03, 04, 05, 12, 14, 23. -/
abbrev tabC5pend : SimpleGraph (Fin 6) := ofEdges 6 [(0, 3), (0, 4), (0, 5), (1, 2), (1, 4), (2, 3)]
/-- Table 5, row 5: triangle with a pendant path of length 3, edges 04, 05, 12, 13, 14, 23. -/
abbrev tabTriP3 : SimpleGraph (Fin 6) := ofEdges 6 [(0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (2, 3)]
/-- Table 5, row 6: `G₅` with a pendant edge at the middle of its path, edges 01, 04, 05, 12, 13,
23. -/
abbrev tabG5pend : SimpleGraph (Fin 6) := ofEdges 6 [(0, 1), (0, 4), (0, 5), (1, 2), (1, 3), (2, 3)]
/-- Table 5, row 7: bowtie with a pendant edge, edges 01, 04, 05, 12, 13, 14, 23. -/
abbrev tabBowtiePend : SimpleGraph (Fin 6) :=
  ofEdges 6 [(0, 1), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (2, 3)]
/-- Table 5, row 8: `K₁ ∨ (K₄ − e)` with a pendant edge at the apex, edges 01, 02, 03, 04, 05,
12, 13, 14, 23, 24. -/
abbrev tabK1K4ePend : SimpleGraph (Fin 6) :=
  ofEdges 6 [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4)]
/-- Table 5, row 9: `K₅` with a pendant edge, edges 01, 02, 03, 04, 05, 12, 13, 14, 23, 24, 34. -/
abbrev tabK5pend : SimpleGraph (Fin 6) :=
  ofEdges 6 [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4),
    (3, 4)]
/-- Table 5, row 10: `K₁ ∨ (K₃ ⊔ K₂)`, edges 01, 02, 03, 04, 05, 15, 23, 24, 34. -/
abbrev tabK1K3K2 : SimpleGraph (Fin 6) :=
  ofEdges 6 [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 5), (2, 3), (2, 4), (3, 4)]

/-- `G` is (isomorphic to) one of the ten graphs of Table 5. -/
def InTable5 (G : SimpleGraph V) : Prop :=
  Nonempty (G ≃g tabC5) ∨ Nonempty (G ≃g tabG5) ∨ Nonempty (G ≃g tabNet) ∨
    Nonempty (G ≃g tabC5pend) ∨ Nonempty (G ≃g tabTriP3) ∨ Nonempty (G ≃g tabG5pend) ∨
    Nonempty (G ≃g tabBowtiePend) ∨ Nonempty (G ≃g tabK1K4ePend) ∨ Nonempty (G ≃g tabK5pend) ∨
    Nonempty (G ≃g tabK1K3K2)

/-- `K₃ ⊔ K₂` (Corollary 8.7): triangle 012 and the edge 34. -/
abbrev graphK3K2 : SimpleGraph (Fin 5) := ofEdges 5 [(0, 1), (0, 2), (1, 2), (3, 4)]
/-- `K₃ ⊔ P₃` (Corollary 8.7): triangle 012 and the path 3–4–5. -/
abbrev graphK3P3 : SimpleGraph (Fin 6) := ofEdges 6 [(0, 1), (0, 2), (1, 2), (3, 4), (4, 5)]
/-- `paw ⊔ K₂` (Corollary 8.7): the paw (triangle 012 with the pendant edge 03) and the edge 45. -/
abbrev graphPawK2 : SimpleGraph (Fin 6) := ofEdges 6 [(0, 1), (0, 2), (1, 2), (0, 3), (4, 5)]

/-- The non-isolated vertices of `G`. -/
def nonIsolated (G : SimpleGraph V) : Set V := {v | ∃ w, G.Adj v w}

/-- `G` is one of the three graphs `K₃ ⊔ K₂`, `K₃ ⊔ P₃`, `paw ⊔ K₂` of Corollary 8.7, up to
isolated vertices (its induced subgraph on the non-isolated vertices is isomorphic to one of
them). -/
def IsWCLGCase (G : SimpleGraph V) : Prop :=
  Nonempty (G.induce (nonIsolated G) ≃g graphK3K2) ∨
    Nonempty (G.induce (nonIsolated G) ≃g graphK3P3) ∨
    Nonempty (G.induce (nonIsolated G) ≃g graphPawK2)

/-- `K₁ ∨ (K₄ ⊔ K₂)` (Theorem 8.15) on `Fin 7`: `a₁, …, a₄ = 0, 1, 2, 3` (a complete graph),
`b₁, b₂ = 4, 5` (an edge), and `c = 6` joined to all others. -/
def graphK1K4K2 : SimpleGraph (Fin 7) :=
  SimpleGraph.fromRel fun u v =>
    (u.val < 4 ∧ v.val < 4) ∨ (u.val = 4 ∧ v.val = 5) ∨ u.val = 6

instance : DecidableRel graphK1K4K2.Adj := by
  unfold graphK1K4K2; infer_instance

/-! ### The configuration of Theorem 8.15 -/

/-- The **metric star** with `k` legs of length `ℓ`, realized isometrically as the set of points
`t e_i` (`0 ≤ t ≤ ℓ`, `i < k`) of `ℝ^k` with the `ℓ₁` metric (`PiLp 1`): two points on one leg
are at distance `|t − s|`, on different legs at distance `t + s`.  The center is `0`. -/
def metricStar (k : ℕ) (ℓ : ℝ) : Type :=
  {x : PiLp 1 (fun _ : Fin k => ℝ) // ∃ i : Fin k, ∃ t ∈ Set.Icc (0 : ℝ) ℓ,
    x = WithLp.toLp 1 (Pi.single i t)}

noncomputable instance (k : ℕ) (ℓ : ℝ) : MetricSpace (metricStar k ℓ) := by
  unfold metricStar; infer_instance

/-- The point at distance `t` from the center on leg `i` of `metricStar k ℓ`. -/
def starPt {k : ℕ} {ℓ : ℝ} (i : Fin k) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) ℓ) : metricStar k ℓ :=
  ⟨WithLp.toLp 1 (Pi.single i t), i, t, ht, rfl⟩

/-- The space `X = T₄ × T₃` of Theorem 8.15: metric stars with four and three legs of length
`10³`, with the `ℓ₂` product metric (`WithLp 2`). -/
abbrev XStar : Type := WithLp 2 (metricStar 4 1000 × metricStar 3 1000)

/-- The configuration of Theorem 8.15 (vertex labels of `graphK1K4K2`): `a_i` at distance `360`
on leg `i` of `T₄` times the center of `T₃`; `b_j` at the center of `T₄` times distance `325` on
leg `j` of `T₃`; `c` at the center of `T₄` times distance `627` on leg `3` of `T₃` (legs
numbered from `0` in Lean). -/
noncomputable def configK1K4K2 : Fin 7 → XStar := fun v =>
  let h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1000 := ⟨le_refl _, by norm_num⟩
  let h360 : (360 : ℝ) ∈ Set.Icc (0 : ℝ) 1000 := ⟨by norm_num, by norm_num⟩
  let h325 : (325 : ℝ) ∈ Set.Icc (0 : ℝ) 1000 := ⟨by norm_num, by norm_num⟩
  let h627 : (627 : ℝ) ∈ Set.Icc (0 : ℝ) 1000 := ⟨by norm_num, by norm_num⟩
  match v with
  | 0 => WithLp.toLp 2 (starPt 0 360 h360, starPt 0 0 h0)
  | 1 => WithLp.toLp 2 (starPt 1 360 h360, starPt 0 0 h0)
  | 2 => WithLp.toLp 2 (starPt 2 360 h360, starPt 0 0 h0)
  | 3 => WithLp.toLp 2 (starPt 3 360 h360, starPt 0 0 h0)
  | 4 => WithLp.toLp 2 (starPt 0 0 h0, starPt 0 325 h325)
  | 5 => WithLp.toLp 2 (starPt 0 0 h0, starPt 1 325 h325)
  | 6 => WithLp.toLp 2 (starPt 0 0 h0, starPt 2 627 h627)

/-! ### §10.2: convex polygons and the forms `F_k` -/

/-- The Euclidean distance `|pq|` in the plane `ℝ × ℝ`. -/
noncomputable def eucl (p q : ℝ × ℝ) : ℝ := Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)

/-- `(p_0, …, p_N)` is a **convex polygon in the plane, degenerate ones included** (§10.2): its
edges `p_i → p_{i+1}` (indices mod `N + 1`) have lengths `ℓ_i ≥ 0` and directions `θ_i` that turn
monotonically (counterclockwise or clockwise) through at most one full turn.  This is the boundary
of a compact convex set traversed once; coincident and collinear vertices, and polygons whose
convex hull is a segment or a point, are included.  Exactness: if the directions of the edges of
positive length span less than a half-turn, they lie in an open half-plane and closure forces all
lengths to be `0` (a point); a span of exactly a half-turn forces a segment traversed forth and
back; otherwise the polygon is a convex polygon traversed once.  These are exactly the polygons
produced by the Reshetnyak step in the proof of Proposition 10.4. -/
def IsConvexPolygon {N : ℕ} (p : Fin (N + 1) → ℝ × ℝ) : Prop :=
  ∃ θ : Fin (N + 1) → ℝ,
    ((Monotone θ ∧ θ (Fin.last N) ≤ θ 0 + 2 * Real.pi) ∨
      (Antitone θ ∧ θ 0 ≤ θ (Fin.last N) + 2 * Real.pi)) ∧
    ∀ i, ∃ ℓ : ℝ, 0 ≤ ℓ ∧ p (finRotate (N + 1) i) - p i = (ℓ * Real.cos (θ i), ℓ * Real.sin (θ i))

/-- `F_k(d) = (m² − 1) S − E_d − (m − 1) R_k` (§10.2), for a function `d` on `ℤ/(2m+1)`:
`S = ∑_i d(i, i+1)` is the sum over the sides, `E_d` the sum over the edges of `C̄_{2m+1}`, and
`R_k = ∑_j d(k, j)`. -/
noncomputable def Fk (m : ℕ) (d : Fin (2 * m + 1) → Fin (2 * m + 1) → ℝ) (k : Fin (2 * m + 1)) :
    ℝ :=
  ((m : ℝ) ^ 2 - 1) * (∑ i, d i (finRotate (2 * m + 1) i)) - edgeSum (cycleCompl (2 * m + 1)) d -
    ((m : ℝ) - 1) * ∑ j, d k j

/-! ### Definition 8.13: the rows of a leaf

These are the row families of Definition 8.13, as functions of the leaf data.  The verifier
`graphs/cbar/r53_verify.py` differs in form in three ways, to be bridged by the certificate replay
(noted during the statement audit): (a) it also accepts `SYM` rows `d(a,x₁) ≤ d(a,x₂)` from the
symmetry chains of §8.4 ("Frames and boxes"), which come from the normalization by automorphisms,
not from Definition 8.13; (b) it substitutes `p_{e*,k} = d_k` (using `d(e*) = 1`); (c) it adds a
slack variable `s ∈ [0, 10⁴]` (objective coefficient `−1000`) to every row except the mass rows,
and bounds `z ∈ [0, 2 max hi]`.  The families below are supersets of the verifier's (it admits only
genuine triangles and quadruples); every row in them holds at `lpPoint d` for admissible `d`. -/

/-- The **variables of a leaf** (Definition 8.13) for a graph on `Fin n`: the distances `d_uv`,
the products `p_kl = d_k d_l` of distances, the squares `q_k = d_k²`, and a variable `z` that
stands for `C(d)`.  Distances are indexed by pairs `(u, v)` (the files use `u < v`). -/
inductive LPVar (n : ℕ) where
  | d (u v : Fin n)
  | p (u v u' v' : Fin n)
  | q (u v : Fin n)
  | z
  deriving DecidableEq

/-- A **row** `∑ c · x ≤ rhs` with rational coefficients. -/
structure LPRow (n : ℕ) where
  /-- the terms `(variable, coefficient)` -/
  terms : List (LPVar n × ℚ)
  /-- the right-hand side -/
  rhs : ℚ

/-- The row holds at the point `X`. -/
def LPRow.Holds {n : ℕ} (r : LPRow n) (X : LPVar n → ℝ) : Prop :=
  (r.terms.map fun t => (t.2 : ℝ) * X t.1).sum ≤ (r.rhs : ℝ)

/-- The intended point `x*` of a pseudometric `d` (Definition 8.13, text after it): distances,
their products and squares, and `z = C(d)`. -/
noncomputable def lpPoint {n : ℕ} (d : Fin n → Fin n → ℝ) : LPVar n → ℝ
  | .d u v => d u v
  | .p u v u' v' => d u v * d u' v'
  | .q u v => d u v ^ 2
  | .z => Cq d

/-- The leaf data used to build rows: the normalized edge `e* = (a*, b*)`, the edge set, and the
intervals `[lo_uv, hi_uv]` of the distances. -/
structure LeafData (n : ℕ) where
  /-- the edges of `G` (as pairs) -/
  edges : List (Fin n × Fin n)
  /-- the normalized longest edge `e*` -/
  estar : Fin n × Fin n
  /-- lower ends of the distance intervals -/
  lo : Fin n → Fin n → ℚ
  /-- upper ends of the distance intervals -/
  hi : Fin n → Fin n → ℚ

namespace LeafData

variable {n : ℕ} (D : LeafData n)

/-- **(R1) Triangle rows**: the triangle inequalities `d_xz ≤ d_xy + d_yz`, `d(e) ≤ 1` for `e ∈ E`,
and `d(e*) = 1` (as two inequalities). -/
def rowsR1 : Set (LPRow n) :=
  {r | (∃ x y z : Fin n, r = ⟨[(.d x z, 1), (.d x y, -1), (.d y z, -1)], 0⟩) ∨
    (∃ e ∈ D.edges, r = ⟨[(.d e.1 e.2, 1)], 1⟩) ∨
    r = ⟨[(.d D.estar.1 D.estar.2, 1)], 1⟩ ∨ r = ⟨[(.d D.estar.1 D.estar.2, -1)], -1⟩}

/-- The four **McCormick inequalities** for the product `p_kl` of `d_k = d(u,v)`, `d_l = d(u',v')`
with intervals `[l₁, h₁]`, `[l₂, h₂]` [McCormick76]:
`p ≥ l₂ d_k + l₁ d_l − l₁ l₂`, `p ≥ h₂ d_k + h₁ d_l − h₁ h₂`, `p ≤ h₂ d_k + l₁ d_l − l₁ h₂`,
`p ≤ l₂ d_k + h₁ d_l − h₁ l₂`. -/
def mcCormick (u v u' v' : Fin n) : List (LPRow n) :=
  let l₁ := D.lo u v; let h₁ := D.hi u v; let l₂ := D.lo u' v'; let h₂ := D.hi u' v'
  [⟨[(.d u v, l₂), (.d u' v', l₁), (.p u v u' v', -1)], l₁ * l₂⟩,
   ⟨[(.d u v, h₂), (.d u' v', h₁), (.p u v u' v', -1)], h₁ * h₂⟩,
   ⟨[(.p u v u' v', 1), (.d u v, -h₂), (.d u' v', -l₁)], -(l₁ * h₂)⟩,
   ⟨[(.p u v u' v', 1), (.d u v, -l₂), (.d u' v', -h₁)], -(h₁ * l₂)⟩]

/-- The **difference row** of Lemma 8.14 for points `a, b, c, e`, with `μ ± r` the interval of
`d(a,c)`, `μ' ± r'` that of `d(b,c)` and `h = hi_ab`:
`μ (d_be − d_bc) − μ' (d_ae − d_ac) ≤ (h + r + r') d_ce`. -/
def diffRow (a b c e : Fin n) : LPRow n :=
  let μ := (D.lo a c + D.hi a c) / 2; let r := (D.hi a c - D.lo a c) / 2
  let μ' := (D.lo b c + D.hi b c) / 2; let r' := (D.hi b c - D.lo b c) / 2
  ⟨[(.d b e, μ), (.d b c, -μ), (.d a e, -μ'), (.d a c, μ'), (.d c e, -(D.hi a b + r + r'))], 0⟩

/-- **(R2) Ptolemy rows**: Ptolemy's inequality (20) for every quadruple and pairing, written as
`p_{ab,ce} ≤ p_{ac,be} + p_{ae,bc}`; the McCormick inequalities for each product; and the
difference rows of Lemma 8.14. -/
def rowsR2 : Set (LPRow n) :=
  {r | (∃ a b c e : Fin n,
      r = ⟨[(.p a b c e, 1), (.p a c b e, -1), (.p a e b c, -1)], 0⟩) ∨
    (∃ u v u' v' : Fin n, r ∈ D.mcCormick u v u' v') ∨
    (∃ a b c e : Fin n, r = D.diffRow a b c e)}

/-- The **book row** (24) for points `a, b, c, c'`, `t ∈ (0,1)` and `m_c, m_{c'} > 0`:
`d_{cc'} ≤ ∑_{v∈{c,c'}} ((1−t) q_va + t q_vb − t(1−t) q_ab + m_v²)/(2 m_v)`. -/
def bookRow (a b c c' : Fin n) (t mc mc' : ℚ) : LPRow n :=
  ⟨[(.d c c', 1),
    (.q c a, -((1 - t) / (2 * mc))), (.q c b, -(t / (2 * mc))), (.q a b, t * (1 - t) / (2 * mc)),
    (.q c' a, -((1 - t) / (2 * mc'))), (.q c' b, -(t / (2 * mc'))),
    (.q a b, t * (1 - t) / (2 * mc'))],
   mc / 2 + mc' / 2⟩

/-- **(R3) CAT(0) rows**: the Berg–Nikolaev inequalities
`q_xz + q_yw ≤ q_xy + q_yz + q_zw + q_wx` [BN08], secant bounds
`q_k ≤ (lo_k + hi_k) d_k − lo_k hi_k` and tangent bounds `q_k ≥ 2t d_k − t²` (`t` rational) for
each `q_k`, and the book rows (24). -/
def rowsR3 : Set (LPRow n) :=
  {r | (∃ x y z w : Fin n, r = ⟨[(.q x z, 1), (.q y w, 1), (.q x y, -1), (.q y z, -1),
        (.q z w, -1), (.q w x, -1)], 0⟩) ∨
    (∃ u v : Fin n, r = ⟨[(.q u v, 1), (.d u v, -(D.lo u v + D.hi u v))], -(D.lo u v * D.hi u v)⟩) ∨
    (∃ (u v : Fin n) (t : ℚ), r = ⟨[(.d u v, 2 * t), (.q u v, -1)], t ^ 2⟩) ∨
    (∃ (a b c c' : Fin n) (t mc mc' : ℚ), 0 < t ∧ t < 1 ∧ 0 < mc ∧ 0 < mc' ∧
      r = bookRow a b c c' t mc mc')}

/-- **(R4) Mass rows**: `4 ∑_{u<v} λ_u λ_v d_uv ≤ z` for rational probability vectors `λ` on the
vertices. -/
def rowsR4 : Set (LPRow n) :=
  {r | ∃ w : Fin n → ℚ, (∀ v, 0 ≤ w v) ∧ ∑ v, w v = 1 ∧
    r = ⟨(.z, -1) :: ((List.finRange n).flatMap fun u => (List.finRange n).filterMap fun v =>
      if u < v then some (.d u v, 4 * w u * w v) else none), 0⟩}

end LeafData

end CapsetPaper.PartII

end
