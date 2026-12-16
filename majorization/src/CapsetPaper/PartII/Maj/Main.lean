/-
Adapted on 16 Dec 2026 for Lean 4.24 from Tejasvi Singh Tomar's
euclidean-prices-tensors-graphs, anc/lean, 9f03cecf86ec89d913babc70d65d04c19db5d66b.
Apache License 2.0. See upstream/LICENSE. Changes described in README.md.
-/
import CapsetPaper.PartII.Maj.Merge
import PolygonTurn

/-!
# Polygonal majorization and Proposition 10.4

* `MState.solve`: merging at reflex window ends terminates in a convex majorant.
* `exists_majorant`: by induction on the number of vertices; the step glues the comparison triangle
  of `(x_{N-1}, x_N, x_0)` to the majorant of `x_0 … x_{N-1}` (Lemma S in the CAT(0) space gives the
  window invariant), then solves the merge state.
* `polygon_majorization : PolygonMaj`.
-/

section

open OddCycle.Tomar

namespace CapsetPaper.PartII

universe v

/-- **Polygonal majorization** (vertex form of Reshetnyak's majorization theorem): for every closed
polygon `x₀, …, x_N` in a CAT(0) space there is a convex planar polygon `p` (`IsConvexPolygon`)
with `|p_i p_{i+1}| = d(x_i, x_{i+1})` and `d(x_u, x_v) ≤ |p_u p_v|` for all `u, v`. -/
def PolygonMaj : Prop :=
  ∀ (Y : Type v) [MetricSpace Y], Geom.IsCAT0 Y → ∀ (N : ℕ) (x : Fin (N + 1) → Y),
    ∃ p : Fin (N + 1) → ℝ × ℝ, IsConvexPolygon p ∧
      (∀ i, eucl (p i) (p (finRotate (N + 1) i)) = dist (x i) (x (finRotate (N + 1) i))) ∧
      ∀ u w, dist (x u) (x w) ≤ eucl (p u) (p w)

end CapsetPaper.PartII

namespace CapsetPaper.PartII.Maj

open Set Finset

universe v

namespace MState

variable {N : ℕ} {ℓ : ℕ → ℝ} {D : ℕ → ℕ → ℝ}

/-- With one edge in `P`, both window ends are convex. -/
theorem convex_of_one (S : MState N ℓ D) (h : S.a = S.b + 1) :
    S.θ (S.a - 1) ≤ S.tL ∧ S.tR ≤ S.θ S.b + 2 * Real.pi := by
  have hwa := S.hwa; have hwb := S.hwb; have hLw := S.hLw; have hwR := S.hwR; have hLR := S.hLR
  rw [show S.a - 1 = S.b by omega] at hwa ⊢
  constructor <;> linarith

/-- **Solve**: every merge state yields a convex majorant. -/
theorem solve (hℓ : ∀ i, 0 ≤ ℓ i) (hDs : ∀ u v, D u v = D v u) (hD0 : ∀ u, D u u = 0) :
    ∀ k (S : MState N ℓ D), S.a - S.b = k → ∃ q θ, IsMajorant N ℓ D q θ := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro S hk
    by_cases hcv : S.θ (S.a - 1) ≤ S.tL ∧ S.tR ≤ S.θ S.b + 2 * Real.pi
    · exact ⟨S.pos, S.θfin, S.finish hℓ hDs hcv.1 hcv.2⟩
    have h2 : S.b + 2 ≤ S.a := by
      by_contra hc
      exact hcv (S.convex_of_one (by have := S.hba; omega))
    rcases not_and_or.1 hcv with ha | hb
    · push_neg at ha
      obtain ⟨S', hb', ha'⟩ := S.merge_a hℓ hDs hD0 h2 ha
      exact ih (S'.a - S'.b) (by rw [hb', ha']; omega) S' rfl
    · push_neg at hb
      obtain ⟨S', hb', ha'⟩ := S.merge_b hℓ hDs hD0 h2 hb
      exact ih (S'.a - S'.b) (by rw [hb', ha']; omega) S' rfl

end MState

/-- Side lengths of the polygon `x₀ … x_N` (the last side closes it). -/
noncomputable def sides {Y : Type v} [MetricSpace Y] (x : ℕ → Y) (N : ℕ) (i : ℕ) : ℝ :=
  if i < N then dist (x i) (x (i + 1)) else dist (x N) (x 0)

theorem sides_nonneg {Y : Type v} [MetricSpace Y] (x : ℕ → Y) (N i : ℕ) : 0 ≤ sides x N i := by
  unfold sides; split_ifs <;> exact dist_nonneg

/-- **Existence of convex majorants** (vertex form of Reshetnyak's theorem), `N ≥ 1`. -/
theorem exists_majorant {Y : Type v} [MetricSpace Y] (hY : Geom.IsCAT0 Y) (x : ℕ → Y) :
    ∀ N, 1 ≤ N → ∃ q θ, IsMajorant N (sides x N) (fun u w => dist (x u) (x w)) q θ := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    have hd : sides x 1 0 = dist (x 0) (x 1) := by simp [sides]
    have hd1 : sides x 1 1 = dist (x 1) (x 0) := by simp [sides]
    refine ⟨fun i => if i = 0 then 0 else polar (dist (x 0) (x 1)) 0,
      fun i => if i = 0 then 0 else Real.pi, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
    · intro i hi
      have : i = 0 := by omega
      subst this; simp [hd]
    · simp only [one_ne_zero, if_false, hd1, dist_comm (x 1) (x 0), ite_true]
      rw [show Real.pi = 0 + Real.pi by ring, polar_add_pi]; ring
    · intro i hi
      have : i = 0 := by omega
      subst this; simp
      linarith [Real.pi_pos]
    · simp
      linarith [Real.pi_pos]
    · intro u hu w hw
      have hpi := Real.pi_pos
      interval_cases u <;> interval_cases w <;>
        simp [norm_polar dist_nonneg, dist_comm (x 1) (x 0)]
  | succ N hN ih =>
    obtain ⟨q, θ, hM⟩ := ih
    have hpi := Real.pi_pos
    set ℓ := sides x (N + 1) with hℓdef
    set D : ℕ → ℕ → ℝ := fun u w => dist (x u) (x w) with hDdef
    have hℓ : ∀ i, 0 ≤ ℓ i := sides_nonneg x (N + 1)
    have hℓN : ∀ i < N, ℓ i = sides x N i := fun i hi => by
      simp only [hℓdef, sides, if_pos hi, if_pos (by omega : i < N + 1)]
    have hpN : ℓ N = dist (x N) (x (N + 1)) := by simp [hℓdef, sides]
    have hqM : ℓ (N + 1) = dist (x (N + 1)) (x 0) := by simp [hℓdef, sides]
    have hcN : sides x N N = dist (x N) (x 0) := by simp [sides]
    set c := dist (x N) (x 0) with hc
    set p := dist (x N) (x (N + 1)) with hp
    set r := dist (x (N + 1)) (x 0) with hr
    have hc0 : 0 ≤ c := dist_nonneg
    obtain ⟨γa, γb, hγa, hγb, hγ, htri⟩ := tri_construct (c := c) (p := p) (q := r) hc0 dist_nonneg
      dist_nonneg (dist_triangle _ _ _)
      (by rw [hp, hc]; linarith [dist_triangle (x N) (x 0) (x (N + 1)), dist_comm (x 0) (x (N + 1))])
      (by rw [hr, hc, hp]; linarith [dist_triangle (x (N + 1)) (x N) (x 0),
        dist_comm (x (N + 1)) (x N)])
    set tw := θ N with htw
    set tL := tw - γa with htL
    set tR := tw + γb with htR
    -- telescoping the majorant of `x₀ … x_N`
    have htel : ∀ i ≤ N, q i - q 0 = ∑ k ∈ Ico 0 i, polar (sides x N k) (θ k) := by
      intro i hi
      induction i with
      | zero => simp
      | succ i ihi =>
        rw [Finset.sum_Ico_succ_top (Nat.zero_le _), ← ihi (by omega), ← hM.edge i (by omega)]
        ring
    have hwin : ∑ i ∈ Ico 0 N, polar (ℓ i) (θ i) = -polar c tw := by
      rw [Finset.sum_congr rfl fun i hi => by rw [hℓN i (Finset.mem_Ico.1 hi).2], ← htel N le_rfl,
        ← hcN]
      have := hM.close
      rw [← this]; ring
    have hclose : polar (∑ i ∈ Ico N (N + 1), ℓ i) tL + polar (ℓ (N + 1) + ∑ i ∈ range 0, ℓ i) tR =
        polar c tw := by
      rw [Finset.sum_Ico_succ_top le_rfl, Finset.Ico_self, Finset.sum_empty, zero_add,
        Finset.range_zero, Finset.sum_empty, add_zero, hpN, hqM]
      have e := congrArg (fun z => z * Complex.exp ((tw : ℂ) * Complex.I)) htri
      simp only [add_mul, polar_mul_exp] at e
      rw [show -γa + tw = tL by rw [htL]; ring, show γb + tw = tR by rw [htR]; ring] at e
      rw [e]; simp [polar]
    let G : MGeom (N + 1) ℓ :=
      { b := 0, a := N, hba := by omega, haN := by omega, qb := q 0, θ := θ, c := c, tw := tw,
        tL := tL, tR := tR
        hturn := fun i _ h3 => hM.turn i (by omega)
        hwa := by
          have := hM.turn (N - 1) (by omega)
          rw [show N - 1 + 1 = N by omega] at this
          exact this
        hwb := hM.turnN
        hc := hc0
        hwin := hwin
        hLw := ⟨by rw [htL]; linarith, by rw [htL]; linarith⟩
        hwR := by rw [htR]; linarith
        hLR := by rw [htR, htL]; linarith
        hclose := hclose }
    have posP : ∀ u ≤ N, G.pos u = q u := by
      intro u hu
      have e := G.pos_sub_b (u := u) (Nat.zero_le _) hu
      rw [MGeom.pos_b] at e
      change G.pos u - q 0 = ∑ k ∈ Ico 0 u, polar (ℓ k) (θ k) at e
      rw [Finset.sum_congr rfl fun i hi => by
        rw [hℓN i (by have := (Finset.mem_Ico.1 hi).2; omega)], ← htel u hu] at e
      rw [show G.pos u = q 0 + (q u - q 0) by rw [← e]; ring]; ring
    have posM : G.pos (N + 1) = q N + polar p tL := by
      have e := G.pos_left (i := N + 1) (by change N ≤ N + 1; omega) le_rfl
      change G.pos (N + 1) = G.pos N + polar (∑ k ∈ Ico N (N + 1), ℓ k) tL at e
      rw [e, posP N le_rfl, Finset.sum_Ico_succ_top le_rfl, Finset.Ico_self, Finset.sum_empty,
        zero_add, hpN]
    have pos0 : G.pos 0 = q 0 := G.pos_b
    have hclose0 : G.pos 0 - G.pos (N + 1) = polar r tR := by
      have := G.pos_close; rw [hqM] at this; exact this
    have dNM : ‖G.pos N - G.pos (N + 1)‖ = p := by
      rw [posM, posP N le_rfl, show q N - (q N + polar p tL) = -polar p tL by ring, norm_neg,
        norm_polar dist_nonneg]
    have dM0 : ‖G.pos (N + 1) - G.pos 0‖ = r := by
      rw [norm_sub_rev, hclose0, norm_polar dist_nonneg]
    have dom : ∀ u ≤ N, ∀ w ≤ N, D u w ≤ ‖G.pos u - G.pos w‖ := fun u hu w hw => by
      rw [posP u hu, posP w hw]; exact hM.dom u hu w hw
    refine MState.solve hℓ (fun u w => dist_comm _ _) (fun u => dist_self _) (N - 0)
      ⟨G, ?_, ?_, ?_⟩ rfl
    · intro u w hu hua hw hwa
      exact dom u hua w hwa
    · -- (IT): the vertices `N`, `N + 1`, `0`
      intro u w hu hw
      change N ≤ u ∧ u ≤ N + 1 ∨ u ≤ 0 at hu
      change N ≤ w ∧ w ≤ N + 1 ∨ w ≤ 0 at hw
      change D u w ≤ ‖G.pos u - G.pos w‖
      have hcases : ∀ y, (N ≤ y ∧ y ≤ N + 1 ∨ y ≤ 0) → y ≤ N ∨ y = N + 1 := fun y hy => by omega
      rcases hcases u hu with hu' | rfl <;> rcases hcases w hw with hw' | rfl
      · exact dom u hu' w hw'
      · rcases (show u = N ∨ u = 0 by omega) with h | h <;> rw [h]
        · show dist (x N) (x (N + 1)) ≤ ‖G.pos N - G.pos (N + 1)‖
          rw [dNM]
        · show dist (x 0) (x (N + 1)) ≤ ‖G.pos 0 - G.pos (N + 1)‖
          rw [norm_sub_rev, dM0, dist_comm]
      · rcases (show w = N ∨ w = 0 by omega) with h | h <;> rw [h]
        · show dist (x (N + 1)) (x N) ≤ ‖G.pos (N + 1) - G.pos N‖
          rw [norm_sub_rev, dNM, dist_comm]
        · show dist (x (N + 1)) (x 0) ≤ ‖G.pos (N + 1) - G.pos 0‖
          rw [dM0]
      · simp [hDdef]
    · -- (IX): Lemma S along the geodesic `x_N → x_0`
      intro u w hu hua hw z hz
      change u ≤ N at hua
      change N ≤ w ∧ w ≤ N + 1 ∨ w ≤ 0 at hw
      change z ∈ segment ℝ (G.pos N) (q 0) at hz
      change D u w ≤ ‖G.pos u - z‖ + ‖z - G.pos w‖
      rcases (show w ≤ N ∨ w = N + 1 by omega) with hw' | rfl
      · exact (dom u hua w hw').trans (norm_sub_le_norm_sub_add_norm_sub _ _ _)
      · obtain ⟨γ, hγ⟩ := hY.1 (x N) (x 0)
        obtain ⟨α, β, hα, hβ, hab, rfl⟩ := hz
        have hz' : α • G.pos N + β • q 0 = G.pos N + (β : ℂ) * (q 0 - G.pos N) := by
          rw [show α = 1 - β by linarith]; simp only [Complex.real_smul]; push_cast; ring
        have hAB : ‖G.pos N - q 0‖ = dist (x N) (x 0) := by
          rw [posP N le_rfl, ← norm_neg, neg_sub, hM.close, hcN, norm_polar dist_nonneg]
        have hβ1 : β ∈ Icc (0 : ℝ) 1 := ⟨hβ, by linarith⟩
        have e1 := lemmaS hY hγ (v := x u) (A := G.pos N) (B := q 0) (V := G.pos u) hAB
          (dom u hua N le_rfl)
          (by have := dom u hua 0 (Nat.zero_le _); rwa [pos0] at this) hβ1
        have e2 := lemmaS hY hγ (v := x (N + 1)) (A := G.pos N) (B := q 0) (V := G.pos (N + 1)) hAB
          (by rw [dist_comm, norm_sub_rev, dNM])
          (by rw [← pos0, dM0]) hβ1
        rw [hz']
        calc D u (N + 1) = dist (x u) (x (N + 1)) := rfl
          _ ≤ dist (x u) (γ (β * dist (x N) (x 0))) + dist (γ (β * dist (x N) (x 0))) (x (N + 1)) :=
            dist_triangle _ _ _
          _ ≤ _ := by
            rw [dist_comm (γ _)]
            rw [norm_sub_rev (G.pos N + _ * _)]
            exact add_le_add e1 e2

theorem eucl_eq_norm (z w : ℂ) : eucl (z.re, z.im) (w.re, w.im) = ‖z - w‖ := by
  unfold eucl
  rw [← Real.sqrt_sq (norm_nonneg (z - w)), norm_sq_eq]
  simp only [Complex.sub_re, Complex.sub_im]

theorem IsMajorant.mono {N : ℕ} {ℓ : ℕ → ℝ} {D : ℕ → ℕ → ℝ} {q : ℕ → ℂ} {θ : ℕ → ℝ}
    (h : IsMajorant N ℓ D q θ) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ N) : θ i ≤ θ j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_refl _
  | succ j hij ih => exact (ih (by omega)).trans (h.turn j (by omega)).1

/-- **Polygonal majorization** (vertex form of Reshetnyak's majorization theorem). -/
theorem polygon_majorization : PolygonMaj.{v} := by
  intro Y _ hY N x
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · subst h0
    refine ⟨fun _ => (0, 0), ⟨fun _ => 0, Or.inl ⟨monotone_const, by simp; positivity⟩,
      fun i => ⟨0, le_refl _, by ext <;> simp⟩⟩, fun i => ?_, fun u w => ?_⟩
    · have : finRotate (0 + 1) i = i := Fin.ext (by
        have h1 := (finRotate (0 + 1) i).2; have h2 := i.2; omega)
      rw [this, dist_self]; simp [eucl]
    · have : u = w := Fin.ext (by have := u.2; have := w.2; omega)
      rw [this, dist_self]; simp [eucl]
  -- `N ≥ 1`
  let xn : ℕ → Y := fun i => if h : i < N + 1 then x ⟨i, h⟩ else x 0
  have hxn : ∀ i : Fin (N + 1), xn i = x i := fun i => by
    show (if h : (i : ℕ) < N + 1 then x ⟨i, h⟩ else x 0) = x i
    rw [dif_pos i.2]
  obtain ⟨q, θ, hM⟩ := exists_majorant hY xn N hpos
  refine ⟨fun i => ((q i).re, (q i).im), ⟨fun i => θ i, Or.inl ⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · intro i j hij
    exact hM.mono hij (by omega)
  · simpa using hM.turnN.2
  · intro i
    by_cases hi : (i : ℕ) < N
    · have hrot : (finRotate (N + 1) i : ℕ) = i + 1 := by
        rw [coe_finRotate_of_ne_last]
        intro h; rw [h] at hi; simp at hi
      refine ⟨sides xn N i, sides_nonneg xn N i, ?_⟩
      have e := hM.edge i hi
      dsimp only
      rw [hrot]
      ext
      · simp only [Prod.fst_sub]; rw [← Complex.sub_re, e, polar_re]
      · simp only [Prod.snd_sub]; rw [← Complex.sub_im, e, polar_im]
    · have hl : i = Fin.last N := Fin.ext (by have := i.2; simp; omega)
      subst hl
      refine ⟨sides xn N N, sides_nonneg xn N N, ?_⟩
      have e := hM.close
      dsimp only
      rw [finRotate_last]
      ext
      · simp only [Prod.fst_sub, Fin.val_zero, Fin.val_last]; rw [← Complex.sub_re, e, polar_re]
      · simp only [Prod.snd_sub, Fin.val_zero, Fin.val_last]; rw [← Complex.sub_im, e, polar_im]
  · intro i
    rw [eucl_eq_norm, norm_sub_rev, ← hxn, ← hxn]
    by_cases hi : (i : ℕ) < N
    · have hrot : (finRotate (N + 1) i : ℕ) = i + 1 := by
        rw [coe_finRotate_of_ne_last]
        intro h; rw [h] at hi; simp at hi
      rw [hrot, hM.edge i hi, norm_polar (sides_nonneg xn N i)]
      simp [sides, hi]
    · have hl : i = Fin.last N := Fin.ext (by have := i.2; simp; omega)
      subst hl
      rw [finRotate_last, Fin.val_zero, Fin.val_last, hM.close, norm_polar (sides_nonneg xn N N)]
      simp [sides]
  · intro u w
    rw [eucl_eq_norm, ← hxn, ← hxn]
    exact hM.dom u (by omega) w (by omega)

end CapsetPaper.PartII.Maj

end
