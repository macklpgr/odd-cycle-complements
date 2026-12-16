/-
Adapted on 16 Dec 2026 for Lean 4.24 from Tejasvi Singh Tomar's
euclidean-prices-tensors-graphs, anc/lean, 9f03cecf86ec89d913babc70d65d04c19db5d66b.
Apache License 2.0. See upstream/LICENSE. Changes described in README.md.
-/
import CapsetPaper.Metric.Proof.Ptolemy
import CapsetPaper.Metric.Proof.AngleTriangle

/-!
# Euclidean cones: the cone metric

* `cone_formula_triangle`: the triangle inequality for `√(t² + r² - 2tr cos γ)` with angles in
  `[0, π]` and `γ ≤ α + β` (straighten the angle `α + β` to `min(α + β, π)` and use the triangle
  inequality in `ℂ`).
* `cone_exists_proof : cone_exists` [BH, I.5.6]: for `diam Z ≤ π` the formula is a metric on
  `Option ({t // 0 < t} × Z)` (the apex is `none`), with polar coordinates
  `ι t u = some (t, u)` for `t > 0` and `none` for `t ≤ 0`; for empty `Z` the cone is empty.
* `cone_antipodal_proof : cone_antipodal`.
-/

section

namespace CapsetPaper.Geom

open Set

universe u v

/-- **Triangle inequality for the cone formula.** -/
theorem cone_formula_triangle {t s r α β γ : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (hr : 0 ≤ r)
    (_hα0 : 0 ≤ α) (hαπ : α ≤ Real.pi) (hβ0 : 0 ≤ β) (hβπ : β ≤ Real.pi) (hγ0 : 0 ≤ γ)
    (hγπ : γ ≤ Real.pi) (hγ : γ ≤ α + β) :
    Real.sqrt (t ^ 2 + r ^ 2 - 2 * t * r * Real.cos γ) ≤
      Real.sqrt (t ^ 2 + s ^ 2 - 2 * t * s * Real.cos α) +
        Real.sqrt (s ^ 2 + r ^ 2 - 2 * s * r * Real.cos β) := by
  set β' := min β (Real.pi - α) with hβ'
  have hβ'0 : 0 ≤ β' := le_min hβ0 (by linarith)
  have hβ'β : β' ≤ β := min_le_left _ _
  have hαβ'π : α + β' ≤ Real.pi := by have := min_le_right β (Real.pi - α); linarith
  have hγαβ' : γ ≤ α + β' := by
    rcases le_total β (Real.pi - α) with h | h
    · rw [hβ', min_eq_left h]; exact hγ
    · rw [hβ', min_eq_right h]; linarith
  have c1 : Real.cos (α + β') ≤ Real.cos γ := Real.cos_le_cos_of_nonneg_of_le_pi hγ0 hαβ'π hγαβ'
  have c2 : Real.cos β ≤ Real.cos β' := Real.cos_le_cos_of_nonneg_of_le_pi hβ'0 hβπ hβ'β
  have hXW : ‖(⟨t * Real.cos α, t * Real.sin α⟩ : ℂ) - ⟨r * Real.cos β', -(r * Real.sin β')⟩‖ =
      Real.sqrt (t ^ 2 + r ^ 2 - 2 * t * r * Real.cos (α + β')) := by
    rw [cmk_sub, cnorm_mk, Real.cos_add]
    congr 1
    linear_combination t ^ 2 * Real.sin_sq_add_cos_sq α + r ^ 2 * Real.sin_sq_add_cos_sq β'
  have hXY : ‖(⟨t * Real.cos α, t * Real.sin α⟩ : ℂ) - ⟨s, 0⟩‖ =
      Real.sqrt (t ^ 2 + s ^ 2 - 2 * t * s * Real.cos α) := by
    rw [cmk_sub, cnorm_mk]
    congr 1
    linear_combination t ^ 2 * Real.sin_sq_add_cos_sq α
  have hYW : ‖(⟨s, 0⟩ : ℂ) - ⟨r * Real.cos β', -(r * Real.sin β')⟩‖ =
      Real.sqrt (s ^ 2 + r ^ 2 - 2 * s * r * Real.cos β') := by
    rw [cmk_sub, cnorm_mk]
    congr 1
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq β'
  calc Real.sqrt (t ^ 2 + r ^ 2 - 2 * t * r * Real.cos γ)
      ≤ Real.sqrt (t ^ 2 + r ^ 2 - 2 * t * r * Real.cos (α + β')) :=
        Real.sqrt_le_sqrt (by nlinarith [mul_nonneg ht hr])
    _ = _ := hXW.symm
    _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ (⟨s, 0⟩ : ℂ) _
    _ = Real.sqrt (t ^ 2 + s ^ 2 - 2 * t * s * Real.cos α) +
          Real.sqrt (s ^ 2 + r ^ 2 - 2 * s * r * Real.cos β') := by rw [hXY, hYW]
    _ ≤ _ := add_le_add le_rfl (Real.sqrt_le_sqrt (by nlinarith [mul_nonneg hs hr]))

theorem coneDist_zero_left {Z : Type*} [MetricSpace Z] (u : Z) (t' : ℝ) (u' : Z) (ht' : 0 ≤ t') :
    coneDist 0 u t' u' = t' := by
  unfold coneDist
  rw [show (0 : ℝ) ^ 2 + t' ^ 2 - 2 * 0 * t' * Real.cos (dist u u') = t' ^ 2 by ring,
    Real.sqrt_sq ht']

theorem coneDist_comm {Z : Type*} [MetricSpace Z] (t : ℝ) (u : Z) (t' : ℝ) (u' : Z) :
    coneDist t u t' u' = coneDist t' u' t u := by
  unfold coneDist
  rw [dist_comm u u']
  ring_nf

/-- `tu`, `t'u'` with `d(u,u') = π` are at distance `t + t'`. -/
theorem cone_antipodal_proof : cone_antipodal.{u, v} := by
  intro Z _ K _ ι hι u u' t t' ht ht' hπ
  rw [hι t t' u u' ht ht', coneDist, hπ, Real.cos_pi]
  rw [show t ^ 2 + t' ^ 2 - 2 * t * t' * -1 = (t + t') ^ 2 by ring, Real.sqrt_sq (by linarith)]

/-- **The Euclidean cone exists** [BH, I.5.6]. -/
theorem cone_exists_proof : cone_exists.{u} := by
  intro Z _ hZ
  rcases isEmpty_or_nonempty Z with hE | ⟨⟨u₀⟩⟩
  · refine ⟨Z, inferInstance, fun _ u => u, ?_, ?_⟩
    · intro t t' u; exact (hE.false u).elim
    · ext x; exact (hE.false x).elim
  · -- the apex is `none`
    let rad : Option ({t : ℝ // 0 < t} × Z) → ℝ := fun p => p.elim 0 (fun q => q.1.1)
    let dir : Option ({t : ℝ // 0 < t} × Z) → Z := fun p => p.elim u₀ (fun q => q.2)
    have hrad : ∀ p, 0 ≤ rad p := by
      intro p; cases p with
      | none => exact le_refl _
      | some q => exact q.1.2.le
    have hangle : ∀ p q, 0 ≤ dist (dir p) (dir q) ∧ dist (dir p) (dir q) ≤ Real.pi :=
      fun p q => ⟨dist_nonneg, hZ _ _⟩
    let M : MetricSpace (Option ({t : ℝ // 0 < t} × Z)) :=
      { dist := fun p q => coneDist (rad p) (dir p) (rad q) (dir q)
        dist_self := by
          intro p
          show coneDist (rad p) (dir p) (rad p) (dir p) = 0
          unfold coneDist
          rw [dist_self, Real.cos_zero]
          rw [show rad p ^ 2 + rad p ^ 2 - 2 * rad p * rad p * 1 = 0 by ring, Real.sqrt_zero]
        dist_comm := fun p q => coneDist_comm _ _ _ _
        dist_triangle := by
          intro p q w
          show coneDist (rad p) (dir p) (rad w) (dir w) ≤
            coneDist (rad p) (dir p) (rad q) (dir q) + coneDist (rad q) (dir q) (rad w) (dir w)
          exact cone_formula_triangle (hrad p) (hrad q) (hrad w) (hangle p q).1 (hangle p q).2
            (hangle q w).1 (hangle q w).2 (hangle p w).1 (hangle p w).2 (dist_triangle _ _ _)
        eq_of_dist_eq_zero := by
          intro p q h
          change coneDist (rad p) (dir p) (rad q) (dir q) = 0 at h
          unfold coneDist at h
          have hX := Real.sqrt_eq_zero'.1 h
          have hc1 : Real.cos (dist (dir p) (dir q)) ≤ 1 := Real.cos_le_one _
          have hdecomp : rad p ^ 2 + rad q ^ 2 - 2 * rad p * rad q * Real.cos (dist (dir p) (dir q)) =
              (rad p - rad q) ^ 2 + 2 * (rad p * rad q) * (1 - Real.cos (dist (dir p) (dir q))) := by
            ring
          rw [hdecomp] at hX
          have hpq : 0 ≤ rad p * rad q := mul_nonneg (hrad p) (hrad q)
          have h1 : (rad p - rad q) ^ 2 = 0 := by
            nlinarith [sq_nonneg (rad p - rad q), mul_nonneg hpq (sub_nonneg.2 hc1)]
          have h2 : rad p * rad q * (1 - Real.cos (dist (dir p) (dir q))) = 0 := by
            nlinarith [sq_nonneg (rad p - rad q), mul_nonneg hpq (sub_nonneg.2 hc1)]
          have hrr : rad p = rad q := by nlinarith [sq_nonneg (rad p - rad q)]
          cases p with
          | none =>
            cases q with
            | none => rfl
            | some q =>
              exfalso
              have : (0 : ℝ) = q.1.1 := hrr
              linarith [q.1.2]
          | some p =>
            cases q with
            | none =>
              exfalso
              have : p.1.1 = 0 := hrr
              linarith [p.1.2]
            | some q =>
              have ht : p.1.1 = q.1.1 := hrr
              have hpos : 0 < p.1.1 * q.1.1 := mul_pos p.1.2 q.1.2
              have hcos : Real.cos (dist p.2 q.2) = 1 := by
                have : p.1.1 * q.1.1 * (1 - Real.cos (dist p.2 q.2)) = 0 := h2
                rcases mul_eq_zero.1 this with h | h
                · linarith
                · linarith
              have hd0 : dist p.2 q.2 = 0 := by
                have hmem : dist p.2 q.2 ∈ Icc (0 : ℝ) Real.pi := ⟨dist_nonneg, hZ _ _⟩
                have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) Real.pi := ⟨le_refl _, Real.pi_pos.le⟩
                exact Real.injOn_cos hmem h0 (by rw [hcos, Real.cos_zero])
              have hu : p.2 = q.2 := dist_eq_zero.1 hd0
              have hpq' : p = q := Prod.ext (Subtype.ext ht) hu
              rw [hpq'] }
    refine ⟨Option ({t : ℝ // 0 < t} × Z), M,
      fun t u => if h : 0 < t then some (⟨t, h⟩, u) else none, ?_, ?_⟩
    · intro t t' u u' ht ht'
      show coneDist (rad _) (dir _) (rad _) (dir _) = coneDist t u t' u'
      rcases eq_or_lt_of_le ht with h0 | hpos <;> rcases eq_or_lt_of_le ht' with h0' | hpos'
      · subst h0; subst h0'
        simp only [lt_irrefl, dite_false]
        dsimp only [rad, dir, Option.elim]
        rw [coneDist_zero_left u₀ 0 u₀ (le_refl _), coneDist_zero_left u 0 u' (le_refl _)]
      · subst h0
        simp only [lt_irrefl, dite_false, hpos', dite_true]
        dsimp only [rad, dir, Option.elim]
        rw [coneDist_zero_left u₀ t' u' hpos'.le, coneDist_zero_left u t' u' hpos'.le]
      · subst h0'
        simp only [lt_irrefl, dite_false, hpos, dite_true]
        dsimp only [rad, dir, Option.elim]
        rw [coneDist_comm t u 0 u', coneDist_zero_left u' t u hpos.le, coneDist_comm,
          coneDist_zero_left u₀ t u hpos.le]
      · simp only [hpos, hpos', dite_true]
        dsimp only [rad, dir, Option.elim]
    · ext p
      simp only [mem_univ, iff_true]
      cases p with
      | none => exact ⟨0, le_refl _, u₀, by simp⟩
      | some q => exact ⟨q.1.1, q.1.2.le, q.2, by simp [q.1.2]⟩

end CapsetPaper.Geom

end

#print axioms CapsetPaper.Geom.cone_formula_triangle
#print axioms CapsetPaper.Geom.cone_exists_proof
#print axioms CapsetPaper.Geom.cone_antipodal_proof
