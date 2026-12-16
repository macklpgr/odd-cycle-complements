/-
Adapted on 16 Dec 2026 for Lean 4.24 from Tejasvi Singh Tomar's
euclidean-prices-tensors-graphs, anc/lean, 9f03cecf86ec89d913babc70d65d04c19db5d66b.
Apache License 2.0. See upstream/LICENSE. Changes described in README.md.
-/
import CapsetPaper.Metric.Geodesic
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Order.Filter.Cofinite
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Pointed ultralimits after rescaling; tangent spaces (blow-ups)

Let `(Y n, o n)` be pointed metric spaces, `s n` scale factors and `ω` an ultrafilter on `ℕ`.
The **pointed ultralimit** of `(Y n, s n · d, o n)` [BH, I.5.50] is the set of sequences
`x = (x n)` with `sup_n s n · d(x n, o n) < ∞`, modulo `lim_ω s n · d(x n, x' n) = 0`, with the
metric `lim_ω s n · d(x n, x' n)`.

**Form (characterization).**  As for cones and directions, we describe the ultralimit by a map
`cls : (∀ n, Y n) → L` ("class of a sequence") into a metric space `L`:

`IsPointedUltralimit ω o s cls` — for all admissible (scaled-bounded) sequences `x, x'`,
`s n · d(x n, x' n) → dist (cls x) (cls x')` along `ω`, and every point of `L` is the class of
an admissible sequence.

This determines `(L, cls)` up to a unique isometry; values of `cls` at non-admissible sequences
are irrelevant.  Existence is `ultralimit_exists` (`Metric/Library.lean`).

* `IsNonprincipal ω` — `ω` contains every cofinite set.
* `IsTangentUltralimit ω y cls` — the paper's **tangent space** `Y_y` (Lemma 2.2): the pointed
  ultralimit of the constant family `(Y, y)` with distances multiplied by `n`, along a
  nonprincipal ultrafilter `ω`.  **Indexing:** the paper's rescaled spaces are indexed by
  `n = 1, 2, …`; Lean's index `n ∈ ℕ` stands for the paper's `n + 1`, so the scale factor is
  `n + 1` (positive for every index, as (H2) requires) and the paper's sequence `(c(t/n))_n`
  is `(c(t/(n+1)))_n`.  The shift is a bijection of index sets carrying nonprincipal
  ultrafilters to nonprincipal ultrafilters, so the family of spaces described is the same.
-/

section

namespace CapsetPaper.Geom

open Set Filter Topology

/-- A **nonprincipal** ultrafilter on `ℕ`: it contains every cofinite set. -/
def IsNonprincipal (ω : Ultrafilter ℕ) : Prop := (ω : Filter ℕ) ≤ Filter.cofinite

variable {Y : ℕ → Type*} [∀ n, MetricSpace (Y n)]

/-- `x` is **admissible**: `n ↦ s n · d(x n, o n)` is bounded. -/
def IsScaledBounded (o : ∀ n, Y n) (s : ℕ → ℝ) (x : ∀ n, Y n) : Prop :=
  BddAbove (range fun n => s n * dist (x n) (o n))

/-- `(L, cls)` is **the pointed ultralimit** of `(Y n, o n)` with distances multiplied by
`s n`, along `ω` [BH, I.5.50]: for admissible `x, x'`, `s n · d(x n, x' n)` converges along `ω`
to `dist (cls x) (cls x')`, and every point of `L` is `cls x` for an admissible `x`. -/
def IsPointedUltralimit (ω : Ultrafilter ℕ) (o : ∀ n, Y n) (s : ℕ → ℝ) {L : Type*}
    [MetricSpace L] (cls : (∀ n, Y n) → L) : Prop :=
  (∀ x x' : ∀ n, Y n, IsScaledBounded o s x → IsScaledBounded o s x' →
      Tendsto (fun n => s n * dist (x n) (x' n)) (ω : Filter ℕ) (𝓝 (dist (cls x) (cls x')))) ∧
    ∀ z : L, ∃ x : ∀ n, Y n, IsScaledBounded o s x ∧ cls x = z

/-- The scale factors of the tangent space: the paper's `n = 1, 2, …`, indexed by `n ∈ ℕ` as
`n + 1`. -/
def tangentScale (n : ℕ) : ℝ := (n : ℝ) + 1

/-- `(L, cls)` is **the tangent space `Y_y`** of the paper (Lemma 2.2): the pointed ultralimit
of `(Y, y)` with distances multiplied by `n` (Lean index `n` ↦ factor `n + 1`, see the module
docstring), along the nonprincipal ultrafilter `ω`. -/
def IsTangentUltralimit {Y₀ : Type*} [MetricSpace Y₀] (ω : Ultrafilter ℕ) (y : Y₀) {L : Type*}
    [MetricSpace L] (cls : (ℕ → Y₀) → L) : Prop :=
  IsNonprincipal ω ∧
    IsPointedUltralimit (Y := fun _ => Y₀) ω (fun _ => y) tangentScale cls

end CapsetPaper.Geom

end
