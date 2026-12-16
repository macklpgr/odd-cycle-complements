/-
Adapted on 16 Dec 2026 for Lean 4.24 from Tejasvi Singh Tomar's
euclidean-prices-tensors-graphs, anc/lean, 9f03cecf86ec89d913babc70d65d04c19db5d66b.
Apache License 2.0. See upstream/LICENSE. Changes described in README.md.
-/
import CapsetPaper.Metric.CAT1
import CapsetPaper.Metric.Angle
import CapsetPaper.Metric.Directions
import CapsetPaper.Metric.Cone
import CapsetPaper.Metric.Ultralimit
import Mathlib.Analysis.Normed.Lp.ProdLp

/-!
# Classical metric-geometry results used by the paper (statements only)

Each `def … : Prop` below is a classical theorem that the paper uses (§2.4, §3, §4, §5 and
Part II, §8) and that the development must **prove** (classical literature
is proved, never assumed).  Nothing here is a hypothesis of any paper statement.

| statement | source |
|---|---|
| `CAT0_iff_comparison` (in `CAT0.lean`) | CN ⇔ triangle comparison [BH, Exercise II.1.9(1)] |
| `CAT0_uniquelyGeodesic` | [BH, II.1.4(1)] |
| `CAT0_projection` | nearest-point projection onto a complete convex set is 1-Lipschitz [BH, II.2.4] |
| `alexAngle_triangle` | angles satisfy the triangle inequality [BH, I.1.14] |
| `CAT0_angle_strict` | angles are limits of comparison angles in the strict sense [BH, II.3.1] |
| `CAT0_first_variation` | first variation formula (5) [BH, II.3.6] |
| `directions_completion_exists` | the completed space of directions exists if a nontrivial geodesic issues from `y` [BH, II.3.18] |
| `CAT0_directions_CAT1` | `Σ̄_y Y` is CAT(1), with distances `≤ π` [BH, II.3.19] |
| `CAT1_unique_geodesic` | points at distance `< π` are joined by a unique geodesic [BH, II.1.4(2)] |
| `CAT1_angle_comparison` | angles `≤` spherical comparison angles, perimeter `< 2π` [BH, II.1.7(4)] |
| `cone_exists` | the cone formula is a metric [BH, I.5.6] |
| `Berestovskii` | `C(Z)` is CAT(0) iff `Z` is CAT(1) [BH, II.3.14] |
| `cone_sector` | the cone over a geodesic of length `β < π` is a planar sector of angle `β` (§2.4) |
| `cone_antipodal` | `tu`, `t'u'` with `d(u,u') = π` are at distance `t + t'` (§2.4) |
| `ultralimit_exists` | pointed ultralimits exist [BH, I.5.50] |
| `ultralimit_complete_geodesic` | ultralimits of geodesic spaces are complete and geodesic [BH, I.5.53] |
| `CAT0_Ptolemaic` | Ptolemy's inequality in CAT(0) spaces [FLS07, Theorem 1.3] |
| `CAT0_BergNikolaev` | the Berg–Nikolaev quadrilateral inequality [BN08] |
| `CAT0_stewart` | comparison + Stewart: `d(v,m_t)² ≤ (1-t)d(v,a)² + t d(v,b)² - t(1-t)d(a,b)²` [BH, II.1.1] |
| `CAT0_book_row` | the book rows (24) of Definition 8.13 (R3) |
| `RTree_CAT0` | metric (ℝ-)trees are CAT(0) [BH, II.1.15] |
| `l2Prod_CAT0` | `ℓ₂` products of CAT(0) spaces are CAT(0) [BH, II.1.16] |

The statements are universe polymorphic (`Type u`).
-/

section

namespace CapsetPaper.Geom

open Set Filter Topology

universe u v w

/-- CAT(0) spaces are uniquely geodesic [BH, II.1.4(1)]. -/
def CAT0_uniquelyGeodesic : Prop :=
  ∀ (X : Type u) [MetricSpace X], IsCAT0 X → IsUniquelyGeodesic X

/-- Nearest-point projection onto a nonempty complete convex subset `C` of a CAT(0) space
exists and is `1`-Lipschitz [BH, II.2.4]. -/
def CAT0_projection : Prop :=
  ∀ (X : Type u) [MetricSpace X], IsCAT0 X → ∀ C : Set X, C.Nonempty → IsComplete C →
    IsGeodConvex C →
      ∃ π : X → X, (∀ x, π x ∈ C) ∧ (∀ x, ∀ z ∈ C, dist x (π x) ≤ dist x z) ∧
        ∀ x y, dist (π x) (π y) ≤ dist x y

/-- Alexandrov angles satisfy the triangle inequality [BH, I.1.14]: for nontrivial geodesics
`c₁, c₂, c₃` issuing from the same point, `∠(c₁, c₃) ≤ ∠(c₁, c₂) + ∠(c₂, c₃)`. -/
def alexAngle_triangle : Prop :=
  ∀ (X : Type u) [MetricSpace X] (y : X) (c₁ c₂ c₃ : ℝ → X), IsGeodesicFrom c₁ y →
    IsGeodesicFrom c₂ y → IsGeodesicFrom c₃ y →
      alexAngle c₁ c₃ ≤ alexAngle c₁ c₂ + alexAngle c₂ c₃

/-- In a CAT(0) space the Alexandrov angle between geodesics issuing from `y` exists as a limit
of comparison angles in the strict sense [BH, II.3.1]. -/
def CAT0_angle_strict : Prop :=
  ∀ (X : Type u) [MetricSpace X], IsCAT0 X → ∀ (y : X) (c c' : ℝ → X), IsGeodesicFrom c y →
    IsGeodesicFrom c' y →
      Tendsto (fun st : ℝ × ℝ => compAngle y (c st.1) (c' st.2))
        (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (alexAngle c c'))

/-- **First variation formula** (paper (5), [BH, II.3.6]): if `c` is a geodesic issuing from
`y` in a CAT(0) space and `z ≠ y`, then
`d(c(t), z) = d(y, z) - t cos ∠_y(c, [y, z]) + o(t)` as `t ↓ 0`. -/
def CAT0_first_variation : Prop :=
  ∀ (X : Type u) [MetricSpace X], IsCAT0 X → ∀ (y z : X) (c : ℝ → X), IsGeodesicFrom c y →
    z ≠ y →
      Tendsto (fun t : ℝ => (dist (c t) z - dist y z + t * Real.cos (alexAngle c (geodPath y z))) / t)
        (𝓝[>] (0 : ℝ)) (𝓝 0)

/-- The completion of the space of directions exists (in the same universe) [BH, II.3.18],
provided some nontrivial geodesic issues from `y`.  (Without that hypothesis it is false: density
forces `Sig = ∅`, while `dir` is a total function on the inhabited type `ℝ → Y`; e.g. at a one-point
space.  Every use in the paper has such a geodesic: in Proposition 4.5 `q ≠ xᵢ` in a geodesic
space, and Lemma 2.2 is applied at points of Hadamard spaces with at least two points.) -/
def directions_completion_exists : Prop :=
  ∀ (Y : Type u) [MetricSpace Y] (y : Y), (∃ c : ℝ → Y, IsGeodesicFrom c y) →
    ∃ (Sig : Type u) (_ : MetricSpace Sig) (dir : (ℝ → Y) → Sig), IsDirectionsCompletion y dir

/-- For a point `y` of a CAT(0) space `Y`, the completion `Σ̄_y Y` of the space of directions is
CAT(1) [BH, II.3.19], and all its distances are at most `π` (paper, §2.4). -/
def CAT0_directions_CAT1 : Prop :=
  ∀ (Y : Type u) [MetricSpace Y], IsCAT0 Y → ∀ (y : Y) (Sig : Type v) [MetricSpace Sig]
    (dir : (ℝ → Y) → Sig), IsDirectionsCompletion y dir → IsCAT1 Sig ∧ DiamLePi Sig

/-- In a CAT(1) space, points at distance `< π` are joined by a unique geodesic
[BH, II.1.4(2)] (existence is part of the definition). -/
def CAT1_unique_geodesic : Prop :=
  ∀ (X : Type u) [MetricSpace X], IsCAT1 X → ∀ (x y : X), dist x y < Real.pi →
    ∀ c c' : ℝ → X, IsGeodesicPath c x y → IsGeodesicPath c' x y →
      EqOn c c' (Icc (0 : ℝ) (dist x y))

/-- In a CAT(1) space, for a geodesic triangle with distinct vertices `x, y, z` and perimeter
`< 2π`, the Alexandrov angle at `x` is at most the angle at `x̄` of the comparison triangle in
`S²`, `γ(d(x,y), d(x,z); d(y,z))` [BH, II.1.7(4)].  (The sides have length `< π`, so the
geodesics `[x, y]`, `[x, z]` are unique and `angleAt` uses them.) -/
def CAT1_angle_comparison : Prop :=
  ∀ (X : Type u) [MetricSpace X], IsCAT1 X → ∀ (x y z : X), x ≠ y → x ≠ z → y ≠ z →
    dist x y + dist y z + dist x z < 2 * Real.pi →
      angleAt x y z ≤ sphCompAngle (dist x y) (dist x z) (dist y z)

/-- The cone formula defines a metric: for every metric space `Z` of diameter `≤ π`, the
Euclidean cone `C(Z)` exists (in the same universe) [BH, I.5.6]. -/
def cone_exists : Prop :=
  ∀ (Z : Type u) [MetricSpace Z], DiamLePi Z →
    ∃ (K : Type u) (_ : MetricSpace K) (ι : ℝ → Z → K), IsEuclideanCone ι

/-- **Berestovskii's theorem** [BH, II.3.14] (for `diam Z ≤ π`): the Euclidean cone `C(Z)` is
CAT(0) if and only if `Z` is CAT(1). -/
def Berestovskii : Prop :=
  ∀ (Z : Type u) [MetricSpace Z] (K : Type v) [MetricSpace K] (ι : ℝ → Z → K), DiamLePi Z →
    IsEuclideanCone ι → (IsCAT0 K ↔ IsCAT1 Z)

/-- (§2.4) Let `Z` be CAT(1) with `diam Z ≤ π` and `c` a geodesic of `Z` from `u` to `u'` of
length `β = d(u,u') < π`.  The cone over `c` is isometric to a planar sector of angle `β`:
`ι (t) (c φ) ↦ t (cos φ, sin φ)` (`t ≥ 0`, `φ ∈ [0, β]`) is distance preserving into `ℝ²`; and
the cone over `c` is convex in `C(Z)` (here: in the cone `K` with polar coordinates `ι`). -/
def cone_sector : Prop :=
  ∀ (Z : Type u) [MetricSpace Z] (K : Type v) [MetricSpace K] (ι : ℝ → Z → K), IsCAT1 Z →
    DiamLePi Z → IsEuclideanCone ι → ∀ (u u' : Z) (c : ℝ → Z), IsGeodesicPath c u u' →
      dist u u' < Real.pi →
        (∀ t t' φ φ' : ℝ, 0 ≤ t → 0 ≤ t' → φ ∈ Icc (0 : ℝ) (dist u u') →
          φ' ∈ Icc (0 : ℝ) (dist u u') →
            dist (ι t (c φ)) (ι t' (c φ')) =
              Real.sqrt ((t * Real.cos φ - t' * Real.cos φ') ^ 2 +
                (t * Real.sin φ - t' * Real.sin φ') ^ 2)) ∧
        IsGeodConvex {p : K | ∃ t : ℝ, 0 ≤ t ∧ ∃ φ ∈ Icc (0 : ℝ) (dist u u'), ι t (c φ) = p}

/-- (§2.4) Two points `tu, t'u'` of `C(Z)` with `d(u, u') = π` are at distance `t + t'` (they are
joined by the path through the apex). -/
def cone_antipodal : Prop :=
  ∀ (Z : Type u) [MetricSpace Z] (K : Type v) [MetricSpace K] (ι : ℝ → Z → K),
    IsConeEmbedding ι → ∀ (u u' : Z) (t t' : ℝ), 0 ≤ t → 0 ≤ t' → dist u u' = Real.pi →
      dist (ι t u) (ι t' u') = t + t'

/-- Pointed ultralimits exist [BH, I.5.50] (here: in the universe of the spaces). -/
def ultralimit_exists : Prop :=
  ∀ (Y : ℕ → Type u) [∀ n, MetricSpace (Y n)] (ω : Ultrafilter ℕ) (o : ∀ n, Y n) (s : ℕ → ℝ),
    (∀ n, 0 ≤ s n) →
      ∃ (L : Type u) (_ : MetricSpace L) (cls : (∀ n, Y n) → L), IsPointedUltralimit ω o s cls

/-- Pointed ultralimits along a nonprincipal ultrafilter (with nonnegative scale factors) are
complete, and ultralimits of geodesic spaces are geodesic [BH, I.5.53].  (For a principal
ultrafilter the ultralimit is a rescaled copy of one `Y n`, which need not be complete.) -/
def ultralimit_complete_geodesic : Prop :=
  ∀ (Y : ℕ → Type u) [∀ n, MetricSpace (Y n)] (ω : Ultrafilter ℕ) (o : ∀ n, Y n) (s : ℕ → ℝ)
    (L : Type v) [MetricSpace L] (cls : (∀ n, Y n) → L), IsNonprincipal ω → (∀ n, 0 ≤ s n) →
      IsPointedUltralimit ω o s cls →
        CompleteSpace L ∧ ((∀ n, IsGeodesicSpace (Y n)) → IsGeodesicSpace L)

/-- **CAT(0) ⇒ Ptolemaic** [FLS07, Theorem 1.3]: for all points `a, b, c, e` of a CAT(0) space
(repetitions allowed), `d(a,b) d(c,e) ≤ d(a,c) d(b,e) + d(a,e) d(b,c)` (paper (20); all three
pairings are instances). -/
def CAT0_Ptolemaic : Prop :=
  ∀ (X : Type u) [MetricSpace X], IsCAT0 X → ∀ a b c e : X,
    dist a b * dist c e ≤ dist a c * dist b e + dist a e * dist b c

/-- **Berg–Nikolaev inequality** [BN08] (rows (R3) of Definition 8.13): for all points
`x, y, z, w` of a CAT(0) space,
`d(x,z)² + d(y,w)² ≤ d(x,y)² + d(y,z)² + d(z,w)² + d(w,x)²`. -/
def CAT0_BergNikolaev : Prop :=
  ∀ (X : Type u) [MetricSpace X], IsCAT0 X → ∀ x y z w : X,
    dist x z ^ 2 + dist y w ^ 2 ≤ dist x y ^ 2 + dist y z ^ 2 + dist z w ^ 2 + dist w x ^ 2

/-- Comparison with a Euclidean triangle and Stewart's theorem [BH, II.1.1] (used for the book
rows): if `m_t = c(t · d(a,b))` is the point at fraction `t ∈ [0,1]` of a geodesic `c` from `a`
to `b` in a CAT(0) space, then
`d(v, m_t)² ≤ (1-t) d(v,a)² + t d(v,b)² - t(1-t) d(a,b)²`. -/
def CAT0_stewart : Prop :=
  ∀ (X : Type u) [MetricSpace X], IsCAT0 X → ∀ (a b v : X) (c : ℝ → X), IsGeodesicPath c a b →
    ∀ t ∈ Icc (0 : ℝ) 1,
      dist v (c (t * dist a b)) ^ 2 ≤
        (1 - t) * dist v a ^ 2 + t * dist v b ^ 2 - t * (1 - t) * dist a b ^ 2

/-- **Book rows** (Definition 8.13 (R3), display (24)): for points `a, b, c, c'` of a
CAT(0) space, `t ∈ (0, 1)` and `m_c, m_{c'} > 0`,
`d(c,c') ≤ ∑_{v ∈ {c,c'}} ((1-t) d(v,a)² + t d(v,b)² - t(1-t) d(a,b)² + m_v²) / (2 m_v)`.
(The paper uses rational `t, m_v`; the inequality holds for real ones.) -/
def CAT0_book_row : Prop :=
  ∀ (X : Type u) [MetricSpace X], IsCAT0 X → ∀ (a b c c' : X) (t mc mc' : ℝ), 0 < t → t < 1 →
    0 < mc → 0 < mc' →
      dist c c' ≤
        ((1 - t) * dist c a ^ 2 + t * dist c b ^ 2 - t * (1 - t) * dist a b ^ 2 + mc ^ 2) /
            (2 * mc) +
          ((1 - t) * dist c' a ^ 2 + t * dist c' b ^ 2 - t * (1 - t) * dist a b ^ 2 + mc' ^ 2) /
            (2 * mc')

/-- An **ℝ-tree** (metric tree) [BH, II.1.15]: a uniquely geodesic metric space such that if
`[y, x] ∩ [x, z] = {x}` then `[y, x] ∪ [x, z] = [y, z]`. -/
def IsRTree (X : Type u) [MetricSpace X] : Prop :=
  IsUniquelyGeodesic X ∧
    ∀ x y z : X, geodSeg y x ∩ geodSeg x z = {x} → geodSeg y x ∪ geodSeg x z = geodSeg y z

/-- Metric trees are CAT(0) [BH, II.1.15]. -/
def RTree_CAT0 : Prop :=
  ∀ (X : Type u) [MetricSpace X], IsRTree X → IsCAT0 X

/-- The `ℓ₂` product of two CAT(0) spaces (metric `√(d₁² + d₂²)`, Mathlib's
`WithLp 2 (X₁ × X₂)`) is CAT(0) [BH, II.1.16]. -/
def l2Prod_CAT0 : Prop :=
  ∀ (X₁ : Type u) (X₂ : Type v) [MetricSpace X₁] [MetricSpace X₂], IsCAT0 X₁ → IsCAT0 X₂ →
    IsCAT0 (WithLp 2 (X₁ × X₂))

end CapsetPaper.Geom

end
