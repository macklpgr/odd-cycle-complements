/-
Adapted on 16 Dec 2026 for Lean 4.24 from Tejasvi Singh Tomar's
euclidean-prices-tensors-graphs, anc/lean, 9f03cecf86ec89d913babc70d65d04c19db5d66b.
Apache License 2.0. See upstream/LICENSE. Changes described in README.md.
-/
import CapsetPaper.PartII.Maj.State
import CapsetPaper.PartII.Maj.Sector

/-!
# The merge step (Proposition 10.4, majorization)

At a reflex window end `q_a` (`t_L < θ_{a-1}`), the triangle `(q_{a-1}, q_a, q_b)` of `P` and `T`
are replaced by the comparison triangle `T' = (q_{a-1}, Z', q_b)` of the cone triangle
`(q_{a-1}, z, q_b)` (`ReflexCfg.main`), and `q_a` becomes a marked point of `T'`.  The invariants
pass to the new state by F2 and F3.
-/

section

namespace CapsetPaper.PartII.Maj

open Set Finset

namespace MGeom

variable {N : ℕ} {ℓ : ℕ → ℝ} (G : MGeom N ℓ)

/-- **The chord** `q_{a-1} → q_b` of `P`: its direction lies in `[θ_{a-1}, t_w]` and keeps the turns
of the smaller polygon in `[0, π]`. -/
theorem chord (hℓ : ∀ i, 0 ≤ ℓ i) (h2 : G.b + 2 ≤ G.a) :
    ∃ c' tw', 0 ≤ c' ∧ polar (ℓ (G.a - 1)) (G.θ (G.a - 1)) + polar G.c G.tw = polar c' tw' ∧
      G.θ (G.a - 1) ≤ tw' ∧ tw' ≤ G.tw ∧ G.θ G.b + Real.pi ≤ tw' ∧
      tw' ≤ G.θ (G.a - 2) + Real.pi := by
  have hpi := Real.pi_pos
  have hwa := G.hwa; have hwb := G.hwb
  have hm1 : G.θ (G.a - 2) ≤ G.θ (G.a - 1) ∧ G.θ (G.a - 1) ≤ G.θ (G.a - 2) + Real.pi := by
    have := G.hturn (G.a - 2) (by omega) (by omega)
    rwa [show G.a - 2 + 1 = G.a - 1 by omega] at this
  have hmb : G.θ G.b ≤ G.θ (G.a - 2) := G.θ_mono (le_refl _) (by omega) (by omega)
  -- the second representation of the chord
  have hrep : polar (ℓ (G.a - 1)) (G.θ (G.a - 1)) + polar G.c G.tw =
      ∑ k ∈ Ico G.b (G.a - 1), polar (ℓ k) (G.θ k + Real.pi) := by
    have h := G.hwin
    rw [show G.a = G.a - 1 + 1 by omega, Finset.sum_Ico_succ_top (by omega)] at h
    simp only [polar_add_pi, Finset.sum_neg_distrib]
    linear_combination h
  by_cases hv : polar (ℓ (G.a - 1)) (G.θ (G.a - 1)) + polar G.c G.tw = 0
  · refine ⟨0, max (G.θ (G.a - 1)) (G.θ G.b + Real.pi), le_refl _, by rw [hv, polar_zero],
      le_max_left _ _, max_le hwa.1 hwb.1, le_max_right _ _, max_le hm1.2 (by linarith)⟩
  obtain ⟨ρ, γ, hρ, hγ, he⟩ := dir_between2 (α := G.θ (G.a - 1)) (β := G.tw)
    (r := ℓ (G.a - 1)) (s := G.c) hwa.1 (by linarith [hwa.2]) (hℓ _) G.hc
  have hρpos : 0 < ρ := by
    rcases eq_or_lt_of_le hρ with h0 | hpos
    · exact absurd (by rw [he, ← h0, polar_zero]) hv
    · exact hpos
  refine ⟨ρ, γ, hρ, he, hγ.1, hγ.2, ?_⟩
  by_cases hcase : G.θ (G.a - 2) - G.θ G.b ≤ Real.pi
  · obtain ⟨ρ1, γ1, hρ1, hγ1, he1⟩ := dir_between_sum (Ico G.b (G.a - 1)) ℓ
      (fun k => G.θ k + Real.pi) (α := G.θ G.b + Real.pi) (β := G.θ (G.a - 2) + Real.pi)
      (by linarith) (by linarith) (fun i _ => hℓ i)
      (fun i hi => by
        rw [Finset.mem_Ico] at hi
        exact ⟨by linarith [G.θ_mono (le_refl _) hi.1 (by omega)],
          by linarith [G.θ_mono hi.1 (by omega : i ≤ G.a - 2) (by omega)]⟩)
    have heq : γ = γ1 := polar_angle_eq hρpos hρ1 (he.symm.trans (hrep.trans he1))
      (by rw [abs_lt]; constructor <;> linarith [hγ.1, hγ.2, hγ1.1, hγ1.2])
    exact ⟨by linarith [hγ1.1], by linarith [hγ1.2]⟩
  · push_neg at hcase
    exact ⟨by linarith [hγ.1], by linarith [hγ.2]⟩

/-- **The chord** `q_a → q_{b+1}` of `P` (merge at the end `b`). -/
theorem chord_b (hℓ : ∀ i, 0 ≤ ℓ i) (h2 : G.b + 2 ≤ G.a) :
    ∃ c' tw', 0 ≤ c' ∧ polar G.c G.tw + polar (ℓ G.b) (G.θ G.b) = polar c' tw' ∧
      G.tw ≤ tw' ∧ tw' ≤ G.θ G.b + 2 * Real.pi ∧ G.θ (G.b + 1) + Real.pi ≤ tw' ∧
      tw' ≤ G.θ (G.a - 1) + Real.pi := by
  have hpi := Real.pi_pos
  have hwa := G.hwa; have hwb := G.hwb
  have hm1 := G.hturn G.b (le_refl _) (by omega)
  have hma : G.θ (G.b + 1) ≤ G.θ (G.a - 1) := G.θ_mono (by omega) (by omega) (by omega)
  have hrep : polar G.c G.tw + polar (ℓ G.b) (G.θ G.b) =
      ∑ k ∈ Ico (G.b + 1) G.a, polar (ℓ k) (G.θ k + Real.pi) := by
    have h := G.hwin
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : G.b < G.a)] at h
    simp only [polar_add_pi, Finset.sum_neg_distrib]
    linear_combination h
  by_cases hv : polar G.c G.tw + polar (ℓ G.b) (G.θ G.b) = 0
  · refine ⟨0, max G.tw (G.θ (G.b + 1) + Real.pi), le_refl _, by rw [hv, polar_zero],
      le_max_left _ _, max_le hwb.2 (by linarith [hm1.2]), le_max_right _ _,
      max_le hwa.2 (by linarith)⟩
  obtain ⟨ρ, γ, hρ, hγ, he⟩ := dir_between2 (α := G.tw) (β := G.θ G.b + 2 * Real.pi)
    (r := G.c) (s := ℓ G.b) hwb.2 (by linarith [hwb.1]) G.hc (hℓ _)
  rw [polar_add_two_pi] at he
  have hρpos : 0 < ρ := by
    rcases eq_or_lt_of_le hρ with h0 | hpos
    · exact absurd (by rw [he, ← h0, polar_zero]) hv
    · exact hpos
  refine ⟨ρ, γ, hρ, he, hγ.1, hγ.2, ?_⟩
  by_cases hcase : G.θ (G.a - 1) - G.θ (G.b + 1) ≤ Real.pi
  · obtain ⟨ρ1, γ1, hρ1, hγ1, he1⟩ := dir_between_sum (Ico (G.b + 1) G.a) ℓ
      (fun k => G.θ k + Real.pi) (α := G.θ (G.b + 1) + Real.pi) (β := G.θ (G.a - 1) + Real.pi)
      (by linarith) (by linarith) (fun i _ => hℓ i)
      (fun i hi => by
        rw [Finset.mem_Ico] at hi
        exact ⟨by linarith [G.θ_mono (by omega) hi.1 hi.2],
          by linarith [G.θ_mono (by omega) (by omega : i ≤ G.a - 1) (by omega)]⟩)
    have heq : γ = γ1 := polar_angle_eq hρpos hρ1 (he.symm.trans (hrep.trans he1))
      (by rw [abs_lt]; constructor <;> linarith [hγ.1, hγ.2, hγ1.1, hγ1.2, hm1.1])
    exact ⟨by linarith [hγ1.1], by linarith [hγ1.2]⟩
  · push_neg at hcase
    exact ⟨by linarith [hγ.1, hwa.1], by linarith [hγ.2, hm1.1]⟩

end MGeom

open ComplexConjugate in
theorem polar_pi_sub (ρ φ : ℝ) : polar ρ (Real.pi - φ) = -conj (polar ρ φ) := by
  apply Complex.ext <;> simp [polar_re, polar_im, Real.cos_pi_sub, Real.sin_pi_sub]

open ComplexConjugate in
theorem norm_conj_sub (z w : ℂ) : ‖conj z - conj w‖ = ‖z - w‖ := by
  rw [← map_sub, Complex.norm_conj]

open ComplexConjugate in
theorem conj_mem_segment {x y w : ℂ} (h : w ∈ segment ℝ (conj x) (conj y)) :
    conj w ∈ segment ℝ x y := by
  obtain ⟨α, β, hα, hβ, hab, rfl⟩ := h
  refine ⟨α, β, hα, hβ, hab, ?_⟩
  simp only [Complex.real_smul, map_add, map_mul, Complex.conj_ofReal, Complex.conj_conj]

namespace MState

variable {N : ℕ} {ℓ : ℕ → ℝ} {D : ℕ → ℕ → ℝ} (S : MState N ℓ D)

/-- `q_a - q_{a-1} = ℓ_{a-1} e^{iθ_{a-1}}`. -/
theorem pos_a_pred : S.pos S.a - S.pos (S.a - 1) = polar (ℓ (S.a - 1)) (S.θ (S.a - 1)) := by
  have h := posOf_succ ℓ S.dir S.b S.qb (S.a - 1)
  rw [show S.a - 1 + 1 = S.a by have := S.hba; omega] at h
  rw [show S.dir (S.a - 1) = S.θ (S.a - 1) by
    rw [MGeom.dir, dirOf_P (by have := S.hba; omega) (by have := S.hba; omega)]] at h
  exact h

/-- **The merge at a reflex end `a`.** -/
theorem merge_a (hℓ : ∀ i, 0 ≤ ℓ i) (hDs : ∀ u v, D u v = D v u) (hD0 : ∀ u, D u u = 0)
    (h2 : S.b + 2 ≤ S.a) (hr : S.tL < S.θ (S.a - 1)) :
    ∃ S' : MState N ℓ D, S'.b = S.b ∧ S'.a = S.a - 1 := by
  have hpi := Real.pi_pos
  have hba := S.hba; have haN := S.haN
  have hwa := S.hwa; have hwb := S.hwb; have hLw := S.hLw; have hwR := S.hwR; have hLR := S.hLR
  obtain ⟨c', tw', hc', hchord, hw1, hw2, hw3, hw4⟩ := S.toMGeom.chord hℓ h2
  set pL := ∑ i ∈ Ico S.a N, ℓ i with hpL
  set pR := ℓ N + ∑ i ∈ range S.b, ℓ i with hpR
  set ℓ1 := ℓ (S.a - 1) with hℓ1d
  have hpL0 : 0 ≤ pL := Finset.sum_nonneg fun i _ => hℓ i
  have hpR0 : 0 ≤ pR := add_nonneg (hℓ N) (Finset.sum_nonneg fun i _ => hℓ i)
  have hℓ1 : 0 ≤ ℓ1 := hℓ _
  have hT : polar pL S.tL + polar pR S.tR = polar S.c S.tw := S.hclose
  -- triangle inequalities for the new triangle `(c', ℓ1 + pL, pR)`
  have nc : S.c ≤ pL + pR := by
    have := norm_add_le (polar pL S.tL) (polar pR S.tR)
    rwa [hT, norm_polar S.hc, norm_polar hpL0, norm_polar hpR0] at this
  have t1 : c' ≤ (ℓ1 + pL) + pR := by
    have := norm_add_le (polar ℓ1 (S.θ (S.a - 1))) (polar S.c S.tw)
    rw [hchord, norm_polar hc', norm_polar hℓ1, norm_polar S.hc] at this
    linarith
  have t2 : ℓ1 + pL ≤ c' + pR := reflex_tri hℓ1 hpL0 S.hc hpR0 hc' hr.le hwa.1 hwa.2 hLw.1
    (by linarith [hLw.2]) hT hchord
  have t3 : pR ≤ c' + (ℓ1 + pL) := by
    have e : polar pR S.tR = polar c' tw' - polar ℓ1 (S.θ (S.a - 1)) - polar pL S.tL := by
      rw [← hchord, ← hT]; ring
    have := norm_sub_le (polar c' tw' - polar ℓ1 (S.θ (S.a - 1))) (polar pL S.tL)
    have h' := norm_sub_le (polar c' tw') (polar ℓ1 (S.θ (S.a - 1)))
    rw [← e, norm_polar hpR0, norm_polar hpL0] at this
    rw [norm_polar hc', norm_polar hℓ1] at h'
    linarith
  obtain ⟨γa, γb, hγa, hγb, hγ, htri⟩ := tri_construct hc' (by linarith) hpR0 t1 t2 t3
  set tL' := tw' - γa with htL'
  set tR' := tw' + γb with htR'
  have hT' : polar (ℓ1 + pL) tL' + polar pR tR' = polar c' tw' := by
    have e := congrArg (fun z => z * Complex.exp ((tw' : ℂ) * Complex.I)) htri
    simp only [add_mul, polar_mul_exp] at e
    rw [show -γa + tw' = tL' by rw [htL']; ring, show γb + tw' = tR' by rw [htR']; ring] at e
    rw [e]; simp [polar]
  -- the new geometry
  have hwin' : ∑ i ∈ Ico S.b (S.a - 1), polar (ℓ i) (S.θ i) = -polar c' tw' := by
    have h := S.hwin
    rw [show S.a = S.a - 1 + 1 by omega, Finset.sum_Ico_succ_top (by omega)] at h
    rw [← hchord]; linear_combination h
  have hclose' : polar (∑ i ∈ Ico (S.a - 1) N, ℓ i) tL' + polar (ℓ N + ∑ i ∈ range S.b, ℓ i) tR' =
      polar c' tw' := by
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : S.a - 1 < N),
      show S.a - 1 + 1 = S.a by omega]
    exact hT'
  let G' : MGeom N ℓ :=
    { b := S.b, a := S.a - 1, hba := by omega, haN := by omega, qb := S.qb, θ := S.θ,
      c := c', tw := tw', tL := tL', tR := tR'
      hturn := fun i h1 h3 => S.hturn i h1 (by omega)
      hwa := by
        rw [show S.a - 1 - 1 = S.a - 2 by omega]
        have := S.hturn (S.a - 2) (by omega) (by omega)
        rw [show S.a - 2 + 1 = S.a - 1 by omega] at this
        exact ⟨by linarith [this.1], hw4⟩
      hwb := ⟨hw3, by linarith [hwb.2]⟩
      hc := hc'
      hwin := hwin'
      hLw := ⟨by rw [htL']; linarith, by rw [htL']; linarith⟩
      hwR := by rw [htR']; linarith
      hLR := by rw [htR', htL']; linarith
      hclose := hclose' }
  -- positions of the new state
  have posP : ∀ u, S.b ≤ u → u ≤ S.a - 1 → G'.pos u = S.pos u := by
    intro u hu hua
    have e1 := G'.pos_sub_b (u := u) hu hua
    have e2 := S.pos_sub_b (u := u) hu (by omega)
    rw [MGeom.pos_b] at e1 e2
    change G'.pos u - S.qb = _ at e1
    rw [show G'.pos u = S.qb + ∑ k ∈ Ico S.b u, polar (ℓ k) (S.θ k) by rw [← e1]; ring,
      show S.pos u = S.qb + ∑ k ∈ Ico S.b u, polar (ℓ k) (S.θ k) by rw [← e2]; ring]
  have posL : ∀ v, S.a ≤ v → v ≤ N →
      G'.pos v = S.pos (S.a - 1) + polar (ℓ1 + ∑ k ∈ Ico S.a v, ℓ k) tL' := by
    intro v hv hvN
    have e := G'.pos_left (i := v) (by change S.a - 1 ≤ v; omega) hvN
    change G'.pos v = G'.pos (S.a - 1) + polar (∑ k ∈ Ico (S.a - 1) v, ℓ k) tL' at e
    rw [e, posP (S.a - 1) (by omega) (le_refl _),
      Finset.sum_eq_sum_Ico_succ_bot (by omega : S.a - 1 < v), show S.a - 1 + 1 = S.a by omega]
  have posR : ∀ v, v ≤ S.b → G'.pos v = S.qb - polar (∑ k ∈ Ico v S.b, ℓ k) tR' := by
    intro v hv
    exact G'.pos_right (i := v) hv
  -- the reflex configuration
  let R : ReflexCfg :=
    { A := S.pos S.a, ℓ1 := ℓ1, pL := pL, c := S.c, pR := pR, c' := c', θ1 := S.θ (S.a - 1),
      tL := S.tL, tw := S.tw, tR := S.tR, tw' := tw', tL' := tL', tR' := tR'
      hℓ1 := hℓ1, hpL := hpL0, hc := S.hc, hpR := hpR0, hc' := hc', hrefl := hr.le
      hθw := hwa.1, hwθ := hwa.2, hLw := hLw.1, hwL := by linarith [hLw.2], hwR := hwR
      hRL := by linarith, hw'1 := hw1, hw'2 := hw2, hT := hT, hchord := hchord, hT' := hT' }
  obtain ⟨F3, F2L, F2R⟩ := R.main
  have hRB : R.Bp = S.qb := by
    show S.pos S.a + polar S.c S.tw = S.qb
    rw [← S.win]; ring
  have hRA1 : R.A1p = S.pos (S.a - 1) := by
    show S.pos S.a - polar ℓ1 (S.θ (S.a - 1)) = S.pos (S.a - 1)
    rw [← S.pos_a_pred]; ring
  have hRA : R.A = S.pos S.a := rfl
  -- descriptions of the old `T`-points
  have Tdesc : ∀ v, (S.a ≤ v ∧ v ≤ N ∨ v ≤ S.b) →
      (∃ s ∈ Icc 0 pL, S.pos v = R.A + polar s S.tL ∧ G'.pos v = R.A1p + polar (ℓ1 + s) tL') ∨
      (∃ s' ∈ Icc 0 pR, S.pos v = R.Bp - polar s' S.tR ∧ G'.pos v = R.Bp - polar s' tR') := by
    intro v hv
    rcases hv with ⟨h1, h3⟩ | h
    · left
      refine ⟨∑ k ∈ Ico S.a v, ℓ k, ⟨Finset.sum_nonneg fun i _ => hℓ i,
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right h3)
          (fun i _ _ => hℓ i)⟩, S.pos_left h1 h3, by rw [posL v h1 h3, hRA1]⟩
    · right
      refine ⟨∑ k ∈ Ico v S.b, ℓ k, ⟨Finset.sum_nonneg fun i _ => hℓ i, ?_⟩,
        by rw [hRB, S.pos_right h], by rw [hRB, posR v h]⟩
      have : ∑ k ∈ Ico v S.b, ℓ k ≤ ∑ k ∈ range S.b, ℓ k := by
        rw [Finset.range_eq_Ico]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left (Nat.zero_le _))
          (fun i _ _ => hℓ i)
      linarith [hℓ N]
  -- old `T`-points move apart (F3 and the chains)
  have spread : ∀ v w, (S.a ≤ v ∧ v ≤ N ∨ v ≤ S.b) → (S.a ≤ w ∧ w ≤ N ∨ w ≤ S.b) →
      ‖S.pos v - S.pos w‖ ≤ ‖G'.pos v - G'.pos w‖ := by
    intro v w hv hw
    rcases Tdesc v hv with ⟨s, hs, e1, e2⟩ | ⟨s, hs, e1, e2⟩ <;>
    rcases Tdesc w hw with ⟨t, ht, f1, f2⟩ | ⟨t, ht, f1, f2⟩
    · rw [e1, e2, f1, f2, add_sub_add_left_eq_sub, add_sub_add_left_eq_sub, norm_polar_sub_same,
        norm_polar_sub_same]; apply le_of_eq; congr 1; ring
    · rw [e1, e2, f1, f2]; exact F3 s hs t ht
    · rw [e1, e2, f1, f2]
      calc ‖(R.Bp - polar s S.tR) - (R.A + polar t S.tL)‖
          = ‖(R.A + polar t S.tL) - (R.Bp - polar s S.tR)‖ := norm_sub_rev _ _
        _ ≤ ‖(R.A1p + polar (ℓ1 + t) tL') - (R.Bp - polar s tR')‖ := F3 t ht s hs
        _ = _ := norm_sub_rev _ _
    · rw [e1, e2, f1, f2, sub_sub_sub_cancel_left, sub_sub_sub_cancel_left, norm_polar_sub_same,
        norm_polar_sub_same]
  -- window paths from the new window (F2)
  have paths : ∀ (t : ℝ), t ∈ Icc (0 : ℝ) 1 → ∀ v, (S.a ≤ v ∧ v ≤ N ∨ v ≤ S.b) →
      ∃ w ∈ segment ℝ (S.pos S.a) (S.pos S.b),
        ‖(S.qb - (t : ℂ) * polar c' tw') - w‖ + ‖w - S.pos v‖ ≤
          ‖(S.qb - (t : ℂ) * polar c' tw') - G'.pos v‖ := by
    intro t ht v hv
    rw [MGeom.pos_b, ← hRB, ← hRA]
    rcases Tdesc v hv with ⟨s, hs, e1, e2⟩ | ⟨s, hs, e1, e2⟩
    · rw [e1, e2]; exact F2L t ht s hs
    · rw [e1, e2]; exact F2R t ht s hs
  -- the new window, parametrized from `q_b`
  have hwinpar : ∀ w' ∈ segment ℝ (G'.pos (S.a - 1)) S.qb, ∃ t ∈ Icc (0 : ℝ) 1,
      w' = S.qb - (t : ℂ) * polar c' tw' := by
    intro w' hw'
    obtain ⟨α, β, hα, hβ, hab, rfl⟩ := hw'
    refine ⟨α, ⟨hα, by linarith⟩, ?_⟩
    have hq : S.qb - G'.pos (S.a - 1) = polar c' tw' := by
      rw [posP (S.a - 1) (by omega) (le_refl _), ← hRA1, ← hRB]
      show R.A + polar R.c R.tw - (R.A - polar R.ℓ1 R.θ1) = polar c' tw'
      rw [← hchord]; ring
    rw [← hq, show β = 1 - α by linarith]
    simp only [Complex.real_smul]; push_cast; ring
  refine ⟨⟨G', ?_, ?_, ?_⟩, rfl, rfl⟩
  · -- (IP)
    intro u v hu hua hv hva
    change S.b ≤ u at hu; change u ≤ S.a - 1 at hua
    change S.b ≤ v at hv; change v ≤ S.a - 1 at hva
    change D u v ≤ ‖G'.pos u - G'.pos v‖
    rw [posP u hu hua, posP v hv hva]
    exact S.IP u v hu (by omega) hv (by omega)
  · -- (IT)
    intro u v hu hv
    change S.a - 1 ≤ u ∧ u ≤ N ∨ u ≤ S.b at hu
    change S.a - 1 ≤ v ∧ v ≤ N ∨ v ≤ S.b at hv
    change D u v ≤ ‖G'.pos u - G'.pos v‖
    have hcase : ∀ x, (S.a - 1 ≤ x ∧ x ≤ N ∨ x ≤ S.b) →
        x = S.a - 1 ∨ (S.a ≤ x ∧ x ≤ N ∨ x ≤ S.b) := fun x hx => by omega
    -- `a - 1` against an old `T`-point
    have key : ∀ v, (S.a ≤ v ∧ v ≤ N ∨ v ≤ S.b) →
        D (S.a - 1) v ≤ ‖G'.pos (S.a - 1) - G'.pos v‖ := by
      intro v hv
      obtain ⟨w, hw, hle⟩ := paths 1 ⟨zero_le_one, le_refl _⟩ v hv
      have hX : S.qb - ((1 : ℝ) : ℂ) * polar c' tw' = S.pos (S.a - 1) := by
        rw [Complex.ofReal_one, one_mul, ← hRB, ← hRA1]
        show R.A + polar R.c R.tw - polar c' tw' = R.A - polar R.ℓ1 R.θ1
        rw [← hchord]; ring
      rw [hX] at hle
      rw [posP (S.a - 1) (by omega) (le_refl _)]
      exact (S.IX' (by omega) (by omega) hv hw).trans hle
    rcases hcase u hu with rfl | hu' <;> rcases hcase v hv with rfl | hv'
    · rw [hD0, sub_self, norm_zero]
    · exact key v hv'
    · rw [hDs, norm_sub_rev]; exact key u hu'
    · exact (S.IT u v hu' hv').trans (spread u v hu' hv')
  · -- (IX)
    intro u v hu hua hv w' hw'
    change S.b ≤ u at hu; change u ≤ S.a - 1 at hua
    change S.a - 1 ≤ v ∧ v ≤ N ∨ v ≤ S.b at hv
    change D u v ≤ ‖G'.pos u - w'‖ + ‖w' - G'.pos v‖
    change w' ∈ segment ℝ (G'.pos (S.a - 1)) S.qb at hw'
    rw [posP u hu hua]
    rcases (show v = S.a - 1 ∨ (S.a ≤ v ∧ v ≤ N ∨ v ≤ S.b) by omega) with rfl | hv'
    · rw [posP (S.a - 1) (by omega) (le_refl _)]
      exact (S.IP u (S.a - 1) hu (by omega) (by omega) (by omega)).trans (norm_sub_le_norm_sub_add_norm_sub _ _ _)
    · obtain ⟨t, ht, rfl⟩ := hwinpar w' hw'
      obtain ⟨w, hw, hle⟩ := paths t ht v hv'
      have h1 := S.IX' hu (by omega) hv' hw
      have h3 := norm_sub_le_norm_sub_add_norm_sub (S.pos u) (S.qb - (t : ℂ) * polar c' tw') w
      linarith

/-- `q_{b+1} - q_b = ℓ_b e^{iθ_b}`. -/
theorem pos_b_succ : S.pos (S.b + 1) = S.qb + polar (ℓ S.b) (S.θ S.b) := by
  have h := posOf_succ ℓ S.dir S.b S.qb S.b
  rw [show S.dir S.b = S.θ S.b by
    rw [MGeom.dir, dirOf_P (le_refl _) S.hba]] at h
  change S.pos (S.b + 1) - S.pos S.b = _ at h
  rw [MGeom.pos_b] at h
  rw [← h]; ring

open ComplexConjugate in
/-- **The merge at a reflex end `b`** (the mirror image of `merge_a`). -/
theorem merge_b (hℓ : ∀ i, 0 ≤ ℓ i) (hDs : ∀ u v, D u v = D v u) (hD0 : ∀ u, D u u = 0)
    (h2 : S.b + 2 ≤ S.a) (hr : S.θ S.b + 2 * Real.pi < S.tR) :
    ∃ S' : MState N ℓ D, S'.b = S.b + 1 ∧ S'.a = S.a := by
  have hpi := Real.pi_pos
  have hba := S.hba; have haN := S.haN
  have hwa := S.hwa; have hwb := S.hwb; have hLw := S.hLw; have hwR := S.hwR; have hLR := S.hLR
  obtain ⟨c', tw', hc', hchord, hw1, hw2, hw3, hw4⟩ := S.toMGeom.chord_b hℓ h2
  set pL := ∑ i ∈ Ico S.a N, ℓ i with hpL
  set pR := ℓ N + ∑ i ∈ range S.b, ℓ i with hpR
  set ℓ1 := ℓ S.b with hℓ1d
  have hpL0 : 0 ≤ pL := Finset.sum_nonneg fun i _ => hℓ i
  have hpR0 : 0 ≤ pR := add_nonneg (hℓ N) (Finset.sum_nonneg fun i _ => hℓ i)
  have hℓ1 : 0 ≤ ℓ1 := hℓ _
  have hT : polar pL S.tL + polar pR S.tR = polar S.c S.tw := S.hclose
  -- conjugated data
  have hTc : polar pR (Real.pi - S.tR) + polar pL (Real.pi - S.tL) = polar S.c (Real.pi - S.tw) := by
    rw [polar_pi_sub, polar_pi_sub, polar_pi_sub, ← hT, map_add]; ring
  have hθc : polar ℓ1 (-S.θ S.b - Real.pi) = -conj (polar ℓ1 (S.θ S.b)) := by
    rw [show -S.θ S.b - Real.pi = Real.pi - (S.θ S.b + 2 * Real.pi) by ring, polar_pi_sub,
      polar_add_two_pi]
  have hchordc : polar ℓ1 (-S.θ S.b - Real.pi) + polar S.c (Real.pi - S.tw) =
      polar c' (Real.pi - tw') := by
    rw [hθc, polar_pi_sub, polar_pi_sub, ← hchord, map_add]; ring
  -- triangle inequalities for the new triangle `(c', pL, pR + ℓ1)`
  have nc : S.c ≤ pL + pR := by
    have := norm_add_le (polar pL S.tL) (polar pR S.tR)
    rwa [hT, norm_polar S.hc, norm_polar hpL0, norm_polar hpR0] at this
  have t1 : c' ≤ pL + (pR + ℓ1) := by
    have := norm_add_le (polar S.c S.tw) (polar ℓ1 (S.θ S.b))
    rw [hchord, norm_polar hc', norm_polar hℓ1, norm_polar S.hc] at this
    linarith
  have t3 : pR + ℓ1 ≤ c' + pL := by
    have := reflex_tri (ℓ1 := ℓ1) (pL := pR) (c := S.c) (pR := pL) (c' := c')
      (θ1 := -S.θ S.b - Real.pi) (tL := Real.pi - S.tR) (tw := Real.pi - S.tw)
      (tR := Real.pi - S.tL) (tw' := Real.pi - tw') hℓ1 hpR0 S.hc hpL0 hc' (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) hTc hchordc
    linarith
  have t2 : pL ≤ c' + (pR + ℓ1) := by
    have e : polar pL S.tL = polar c' tw' - polar ℓ1 (S.θ S.b) - polar pR S.tR := by
      rw [← hchord, ← hT]; ring
    have := norm_sub_le (polar c' tw' - polar ℓ1 (S.θ S.b)) (polar pR S.tR)
    have h' := norm_sub_le (polar c' tw') (polar ℓ1 (S.θ S.b))
    rw [← e, norm_polar hpL0, norm_polar hpR0] at this
    rw [norm_polar hc', norm_polar hℓ1] at h'
    linarith
  obtain ⟨γa, γb, hγa, hγb, hγ, htri⟩ := tri_construct hc' hpL0 (by linarith) t1 t2 t3
  set tL' := tw' - γa with htL'
  set tR' := tw' + γb with htR'
  have hT' : polar pL tL' + polar (pR + ℓ1) tR' = polar c' tw' := by
    have e := congrArg (fun z => z * Complex.exp ((tw' : ℂ) * Complex.I)) htri
    simp only [add_mul, polar_mul_exp] at e
    rw [show -γa + tw' = tL' by rw [htL']; ring, show γb + tw' = tR' by rw [htR']; ring] at e
    rw [e]; simp [polar]
  -- the new geometry
  have hwin' : ∑ i ∈ Ico (S.b + 1) S.a, polar (ℓ i) (S.θ i) = -polar c' tw' := by
    have h := S.hwin
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : S.b < S.a)] at h
    rw [← hchord]; linear_combination h
  have hclose' : polar (∑ i ∈ Ico S.a N, ℓ i) tL' +
      polar (ℓ N + ∑ i ∈ range (S.b + 1), ℓ i) tR' = polar c' tw' := by
    rw [Finset.sum_range_succ, show ℓ N + (∑ i ∈ range S.b, ℓ i + ℓ S.b) = pR + ℓ1 by
      rw [hpR, hℓ1d]; ring]
    exact hT'
  let G' : MGeom N ℓ :=
    { b := S.b + 1, a := S.a, hba := by omega, haN := haN, qb := S.pos (S.b + 1), θ := S.θ,
      c := c', tw := tw', tL := tL', tR := tR'
      hturn := fun i h1 h3 => S.hturn i (by omega) h3
      hwa := ⟨by linarith [hwa.1], hw4⟩
      hwb := ⟨hw3, by linarith [(S.hturn S.b (le_refl _) (by omega)).1]⟩
      hc := hc'
      hwin := hwin'
      hLw := ⟨by rw [htL']; linarith, by rw [htL']; linarith⟩
      hwR := by rw [htR']; linarith
      hLR := by rw [htR', htL']; linarith
      hclose := hclose' }
  -- positions of the new state
  have posP : ∀ u, S.b + 1 ≤ u → u ≤ S.a → G'.pos u = S.pos u := by
    intro u hu hua
    have e1 := G'.pos_sub_b (u := u) hu hua
    have e2 := S.pos_sub_b (u := u) (by omega) hua
    rw [MGeom.pos_b] at e1 e2
    change G'.pos u - S.pos (S.b + 1) = _ at e1
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : S.b < u)] at e2
    rw [show G'.pos u = S.pos (S.b + 1) + ∑ k ∈ Ico (S.b + 1) u, polar (ℓ k) (S.θ k) by
      rw [← e1]; ring, S.pos_b_succ]
    rw [show S.pos u = S.qb + (polar (ℓ S.b) (S.θ S.b) + ∑ k ∈ Ico (S.b + 1) u,
      polar (ℓ k) (S.θ k)) by rw [← e2]; ring]
    ring
  have posL : ∀ v, S.a ≤ v → v ≤ N →
      G'.pos v = S.pos S.a + polar (∑ k ∈ Ico S.a v, ℓ k) tL' := by
    intro v hv hvN
    have e := G'.pos_left (i := v) hv hvN
    change G'.pos v = G'.pos S.a + polar (∑ k ∈ Ico S.a v, ℓ k) tL' at e
    rw [e, posP S.a (by omega) (le_refl _)]
  have posR : ∀ v, v ≤ S.b →
      G'.pos v = S.pos (S.b + 1) - polar (ℓ1 + ∑ k ∈ Ico v S.b, ℓ k) tR' := by
    intro v hv
    have e := G'.pos_right (i := v) (by change v ≤ S.b + 1; omega)
    change G'.pos v = S.pos (S.b + 1) - polar (∑ k ∈ Ico v (S.b + 1), ℓ k) tR' at e
    rw [e, Finset.sum_Ico_succ_top hv]; congr 2; ring
  -- the conjugated reflex configuration at `q_b`
  let R : ReflexCfg :=
    { A := conj S.qb, ℓ1 := ℓ1, pL := pR, c := S.c, pR := pL, c' := c',
      θ1 := -S.θ S.b - Real.pi, tL := Real.pi - S.tR, tw := Real.pi - S.tw,
      tR := Real.pi - S.tL, tw' := Real.pi - tw', tL' := Real.pi - tR', tR' := Real.pi - tL'
      hℓ1 := hℓ1, hpL := hpR0, hc := S.hc, hpR := hpL0, hc' := hc', hrefl := by linarith
      hθw := by linarith, hwθ := by linarith, hLw := by linarith, hwL := by linarith
      hwR := by linarith, hRL := by linarith, hw'1 := by linarith, hw'2 := by linarith
      hT := hTc, hchord := hchordc
      hT' := by
        rw [polar_pi_sub, polar_pi_sub, polar_pi_sub, ← hT', map_add, add_comm ℓ1 pR]; ring }
  obtain ⟨F3, F2L, F2R⟩ := R.main
  have hRB : R.Bp = conj (S.pos S.a) := by
    show conj S.qb + polar S.c (Real.pi - S.tw) = conj (S.pos S.a)
    rw [polar_pi_sub, ← map_neg, ← map_add, ← S.win]; ring_nf
  have hRA1 : R.A1p = conj (S.pos (S.b + 1)) := by
    show conj S.qb - polar ℓ1 (-S.θ S.b - Real.pi) = conj (S.pos (S.b + 1))
    rw [hθc, S.pos_b_succ, map_add]; ring
  have hRA : R.A = conj S.qb := rfl
  -- descriptions of the old `T`-points (conjugated; the chains swap roles)
  have Tdesc : ∀ v, (S.a ≤ v ∧ v ≤ N ∨ v ≤ S.b) →
      (∃ s ∈ Icc 0 pR, conj (S.pos v) = R.A + polar s (Real.pi - S.tR) ∧
        conj (G'.pos v) = R.A1p + polar (ℓ1 + s) (Real.pi - tR')) ∨
      (∃ s' ∈ Icc 0 pL, conj (S.pos v) = R.Bp - polar s' (Real.pi - S.tL) ∧
        conj (G'.pos v) = R.Bp - polar s' (Real.pi - tL')) := by
    intro v hv
    rcases hv with ⟨h1, h3⟩ | h
    · right
      refine ⟨∑ k ∈ Ico S.a v, ℓ k, ⟨Finset.sum_nonneg fun i _ => hℓ i,
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right h3)
          (fun i _ _ => hℓ i)⟩, ?_, ?_⟩
      · rw [hRB, S.pos_left h1 h3, polar_pi_sub, map_add]; ring
      · rw [hRB, posL v h1 h3, polar_pi_sub, map_add]; ring
    · left
      refine ⟨∑ k ∈ Ico v S.b, ℓ k, ⟨Finset.sum_nonneg fun i _ => hℓ i, ?_⟩, ?_, ?_⟩
      · have : ∑ k ∈ Ico v S.b, ℓ k ≤ ∑ k ∈ range S.b, ℓ k := by
          rw [Finset.range_eq_Ico]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.Ico_subset_Ico_left (Nat.zero_le _)) (fun i _ _ => hℓ i)
        linarith [hℓ N]
      · rw [hRA, S.pos_right h, polar_pi_sub, map_sub]; ring
      · rw [hRA1, posR v h, polar_pi_sub, map_sub]; ring
  -- old `T`-points move apart
  have spread : ∀ v w, (S.a ≤ v ∧ v ≤ N ∨ v ≤ S.b) → (S.a ≤ w ∧ w ≤ N ∨ w ≤ S.b) →
      ‖S.pos v - S.pos w‖ ≤ ‖G'.pos v - G'.pos w‖ := by
    intro v w hv hw
    rw [← norm_conj_sub (S.pos v), ← norm_conj_sub (G'.pos v)]
    rcases Tdesc v hv with ⟨s, hs, e1, e2⟩ | ⟨s, hs, e1, e2⟩ <;>
    rcases Tdesc w hw with ⟨t, ht, f1, f2⟩ | ⟨t, ht, f1, f2⟩
    · rw [e1, e2, f1, f2, add_sub_add_left_eq_sub, add_sub_add_left_eq_sub, norm_polar_sub_same,
        norm_polar_sub_same]; apply le_of_eq; congr 1; ring
    · rw [e1, e2, f1, f2]; exact F3 s hs t ht
    · rw [e1, e2, f1, f2]
      calc ‖(R.Bp - polar s (Real.pi - S.tL)) - (R.A + polar t (Real.pi - S.tR))‖
          = ‖(R.A + polar t (Real.pi - S.tR)) - (R.Bp - polar s (Real.pi - S.tL))‖ :=
            norm_sub_rev _ _
        _ ≤ ‖(R.A1p + polar (ℓ1 + t) (Real.pi - tR')) - (R.Bp - polar s (Real.pi - tL'))‖ :=
            F3 t ht s hs
        _ = _ := norm_sub_rev _ _
    · rw [e1, e2, f1, f2, sub_sub_sub_cancel_left, sub_sub_sub_cancel_left, norm_polar_sub_same,
        norm_polar_sub_same]
  -- window paths from the new window
  have paths : ∀ (t : ℝ), t ∈ Icc (0 : ℝ) 1 → ∀ v, (S.a ≤ v ∧ v ≤ N ∨ v ≤ S.b) →
      ∃ w ∈ segment ℝ (S.pos S.a) (S.pos S.b),
        ‖(S.pos S.a + (t : ℂ) * polar c' tw') - w‖ + ‖w - S.pos v‖ ≤
          ‖(S.pos S.a + (t : ℂ) * polar c' tw') - G'.pos v‖ := by
    intro t ht v hv
    have hX : conj (S.pos S.a + (t : ℂ) * polar c' tw') =
        R.Bp - (t : ℂ) * polar R.c' R.tw' := by
      rw [hRB]
      show _ = conj (S.pos S.a) - (t : ℂ) * polar c' (Real.pi - tw')
      rw [polar_pi_sub, map_add, map_mul, Complex.conj_ofReal]; ring
    have key : ∀ W W' : ℂ, (∃ w ∈ segment ℝ R.A R.Bp,
        ‖conj (S.pos S.a + (t : ℂ) * polar c' tw') - w‖ + ‖w - conj W‖ ≤
          ‖conj (S.pos S.a + (t : ℂ) * polar c' tw') - conj W'‖) →
        ∃ w ∈ segment ℝ (S.pos S.a) (S.pos S.b),
          ‖(S.pos S.a + (t : ℂ) * polar c' tw') - w‖ + ‖w - W‖ ≤
            ‖(S.pos S.a + (t : ℂ) * polar c' tw') - W'‖ := by
      intro W W' ⟨w, hw, hle⟩
      refine ⟨conj w, ?_, ?_⟩
      · rw [hRA, hRB] at hw
        rw [segment_symm]
        rw [MGeom.pos_b]
        exact conj_mem_segment hw
      · rw [← norm_conj_sub, ← norm_conj_sub (conj w), Complex.conj_conj, ← norm_conj_sub (_ + _)]
        exact hle
    apply key (S.pos v) (G'.pos v)
    rw [hX]
    rcases Tdesc v hv with ⟨s, hs, e1, e2⟩ | ⟨s, hs, e1, e2⟩
    · rw [e1, e2]; exact F2L t ht s hs
    · rw [e1, e2]; exact F2R t ht s hs
  -- the new window, parametrized from `q_a`
  have hwinpar : ∀ w' ∈ segment ℝ (G'.pos S.a) (S.pos (S.b + 1)), ∃ t ∈ Icc (0 : ℝ) 1,
      w' = S.pos S.a + (t : ℂ) * polar c' tw' := by
    intro w' hw'
    obtain ⟨α, β, hα, hβ, hab, rfl⟩ := hw'
    refine ⟨β, ⟨hβ, by linarith⟩, ?_⟩
    have hq : S.pos (S.b + 1) - S.pos S.a = polar c' tw' := by
      rw [S.pos_b_succ, ← hchord, ← S.win]; ring
    rw [posP S.a (by omega) (le_refl _), ← hq, show α = 1 - β by linarith]
    simp only [Complex.real_smul]; push_cast; ring
  refine ⟨⟨G', ?_, ?_, ?_⟩, rfl, rfl⟩
  · -- (IP)
    intro u v hu hua hv hva
    change S.b + 1 ≤ u at hu; change u ≤ S.a at hua
    change S.b + 1 ≤ v at hv; change v ≤ S.a at hva
    change D u v ≤ ‖G'.pos u - G'.pos v‖
    rw [posP u hu hua, posP v hv hva]
    exact S.IP u v (by omega) hua (by omega) hva
  · -- (IT)
    intro u v hu hv
    change S.a ≤ u ∧ u ≤ N ∨ u ≤ S.b + 1 at hu
    change S.a ≤ v ∧ v ≤ N ∨ v ≤ S.b + 1 at hv
    change D u v ≤ ‖G'.pos u - G'.pos v‖
    have hcase : ∀ x, (S.a ≤ x ∧ x ≤ N ∨ x ≤ S.b + 1) →
        x = S.b + 1 ∨ (S.a ≤ x ∧ x ≤ N ∨ x ≤ S.b) := fun x hx => by omega
    have key : ∀ v, (S.a ≤ v ∧ v ≤ N ∨ v ≤ S.b) →
        D (S.b + 1) v ≤ ‖G'.pos (S.b + 1) - G'.pos v‖ := by
      intro v hv
      obtain ⟨w, hw, hle⟩ := paths 1 ⟨zero_le_one, le_refl _⟩ v hv
      have hX : S.pos S.a + ((1 : ℝ) : ℂ) * polar c' tw' = S.pos (S.b + 1) := by
        rw [Complex.ofReal_one, one_mul, S.pos_b_succ, ← hchord, ← S.win]; ring
      rw [hX] at hle
      rw [posP (S.b + 1) (le_refl _) (by omega)]
      exact (S.IX' (by omega) (by omega) hv hw).trans hle
    rcases hcase u hu with rfl | hu' <;> rcases hcase v hv with rfl | hv'
    · rw [hD0, sub_self, norm_zero]
    · exact key v hv'
    · rw [hDs, norm_sub_rev]; exact key u hu'
    · exact (S.IT u v hu' hv').trans (spread u v hu' hv')
  · -- (IX)
    intro u v hu hua hv w' hw'
    change S.b + 1 ≤ u at hu; change u ≤ S.a at hua
    change S.a ≤ v ∧ v ≤ N ∨ v ≤ S.b + 1 at hv
    change D u v ≤ ‖G'.pos u - w'‖ + ‖w' - G'.pos v‖
    change w' ∈ segment ℝ (G'.pos S.a) (S.pos (S.b + 1)) at hw'
    rw [posP u hu hua]
    rcases (show v = S.b + 1 ∨ (S.a ≤ v ∧ v ≤ N ∨ v ≤ S.b) by omega) with rfl | hv'
    · rw [posP (S.b + 1) (le_refl _) (by omega)]
      exact (S.IP u (S.b + 1) (by omega) hua (by omega) (by omega)).trans
        (norm_sub_le_norm_sub_add_norm_sub _ _ _)
    · obtain ⟨t, ht, rfl⟩ := hwinpar w' hw'
      obtain ⟨w, hw, hle⟩ := paths t ht v hv'
      have h1 := S.IX' (by omega) hua hv' hw
      have h3 := norm_sub_le_norm_sub_add_norm_sub (S.pos u)
        (S.pos S.a + (t : ℂ) * polar c' tw') w
      linarith

end MState

end CapsetPaper.PartII.Maj

end
