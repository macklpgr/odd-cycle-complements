/-
Adapted on 16 Dec 2026 for Lean 4.24 from Tejasvi Singh Tomar's
euclidean-prices-tensors-graphs, anc/lean, 9f03cecf86ec89d913babc70d65d04c19db5d66b.
Apache License 2.0. See upstream/LICENSE. Changes described in README.md.
-/
import CapsetPaper.PartII.Maj.Poly

/-!
# The merge state (Proposition 10.4, majorization)

The current boundary of `P ∪ T` for a polygon `x₀ … x_N`: a convex polygon `P = (q_b … q_a)` with
edge directions `θ_b ≤ … ≤ θ_{a-1}` and window `q_a → q_b` (length `c`, direction `t_w`), and a
triangle `T = (q_a, z, q_b)`, `z = q_N`, glued along the window, with the marked points
`q_{a+1}, …, q_{N-1}` on `[q_a, z]` (direction `t_L`) and `q_0, …, q_{b-1}` on `[z, q_b]` (direction
`t_R`).  All positions are partial sums of the edges from the base point `q_b`.
-/

section

namespace CapsetPaper.PartII.Maj

open Set Finset

/-- Directions of the current boundary edges. -/
noncomputable def dirOf (N b a : ℕ) (θ : ℕ → ℝ) (tL tR : ℝ) (i : ℕ) : ℝ :=
  if b ≤ i ∧ i < a then θ i else if a ≤ i ∧ i < N then tL else tR

/-- Positions of the current boundary (base point `qb` at the vertex `b`). -/
noncomputable def posOf (ℓ : ℕ → ℝ) (dir : ℕ → ℝ) (b : ℕ) (qb : ℂ) (i : ℕ) : ℂ :=
  if b ≤ i then qb + ∑ j ∈ Ico b i, polar (ℓ j) (dir j)
  else qb - ∑ j ∈ Ico i b, polar (ℓ j) (dir j)

theorem posOf_base (ℓ dir : ℕ → ℝ) (b : ℕ) (qb : ℂ) : posOf ℓ dir b qb b = qb := by
  simp [posOf]

theorem posOf_succ (ℓ dir : ℕ → ℝ) (b : ℕ) (qb : ℂ) (i : ℕ) :
    posOf ℓ dir b qb (i + 1) - posOf ℓ dir b qb i = polar (ℓ i) (dir i) := by
  unfold posOf
  by_cases h : b ≤ i
  · rw [if_pos (by omega), if_pos h, Finset.sum_Ico_succ_top h]; ring
  · by_cases h' : b ≤ i + 1
    · have hb : b = i + 1 := by omega
      subst hb
      rw [if_pos (le_refl _), if_neg h, Finset.Ico_self, Finset.sum_empty,
        Finset.sum_Ico_succ_top (le_refl i), Finset.Ico_self, Finset.sum_empty]; ring
    · rw [if_neg h', if_neg h, Finset.sum_eq_sum_Ico_succ_bot (by omega : i < b)]; ring

/-- Telescoping: `q_j - q_i = ∑_{[i, j)} edges`. -/
theorem posOf_sub (ℓ dir : ℕ → ℝ) (b : ℕ) (qb : ℂ) {i j : ℕ} (hij : i ≤ j) :
    posOf ℓ dir b qb j - posOf ℓ dir b qb i = ∑ k ∈ Ico i j, polar (ℓ k) (dir k) := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    rw [Finset.sum_Ico_succ_top hij, ← ih, ← posOf_succ ℓ dir b qb j]; ring

/-- A run of edges with one direction. -/
theorem sum_polar_const (s : Finset ℕ) (ℓ : ℕ → ℝ) (φ : ℝ) :
    ∑ k ∈ s, polar (ℓ k) φ = polar (∑ k ∈ s, ℓ k) φ := by
  simp only [polar]; push_cast; rw [Finset.sum_mul]

theorem dirOf_P {N b a : ℕ} {θ : ℕ → ℝ} {tL tR : ℝ} {i : ℕ} (h1 : b ≤ i) (h2 : i < a) :
    dirOf N b a θ tL tR i = θ i := by
  unfold dirOf; rw [if_pos ⟨h1, h2⟩]

theorem dirOf_L {N b a : ℕ} {θ : ℕ → ℝ} {tL tR : ℝ} {i : ℕ} (h1 : a ≤ i) (h2 : i < N) :
    dirOf N b a θ tL tR i = tL := by
  unfold dirOf; rw [if_neg (by omega), if_pos ⟨h1, h2⟩]

theorem dirOf_R {N b a : ℕ} {θ : ℕ → ℝ} {tL tR : ℝ} {i : ℕ} (hba : b < a) (aN : a ≤ N)
    (h : i < b ∨ i = N) : dirOf N b a θ tL tR i = tR := by
  unfold dirOf; rw [if_neg (by omega), if_neg (by omega)]

/-- **The merge geometry** for the polygon with side lengths `ℓ`. -/
structure MGeom (N : ℕ) (ℓ : ℕ → ℝ) where
  b : ℕ
  a : ℕ
  hba : b < a
  haN : a < N
  qb : ℂ
  θ : ℕ → ℝ
  c : ℝ
  tw : ℝ
  tL : ℝ
  tR : ℝ
  hturn : ∀ i, b ≤ i → i + 1 < a → θ i ≤ θ (i + 1) ∧ θ (i + 1) ≤ θ i + Real.pi
  hwa : θ (a - 1) ≤ tw ∧ tw ≤ θ (a - 1) + Real.pi
  hwb : θ b + Real.pi ≤ tw ∧ tw ≤ θ b + 2 * Real.pi
  hc : 0 ≤ c
  hwin : ∑ i ∈ Ico b a, polar (ℓ i) (θ i) = -polar c tw
  hLw : tL ≤ tw ∧ tw ≤ tL + Real.pi
  hwR : tw ≤ tR
  hLR : tR ≤ tL + Real.pi
  hclose : polar (∑ i ∈ Ico a N, ℓ i) tL + polar (ℓ N + ∑ i ∈ range b, ℓ i) tR = polar c tw

/-- **The merge state**: the geometry together with the domination invariants (IP), (IT), (IX). -/
structure MState (N : ℕ) (ℓ : ℕ → ℝ) (D : ℕ → ℕ → ℝ) extends MGeom N ℓ where
  IP : ∀ u v, b ≤ u → u ≤ a → b ≤ v → v ≤ a →
    D u v ≤ ‖posOf ℓ (dirOf N b a θ tL tR) b qb u - posOf ℓ (dirOf N b a θ tL tR) b qb v‖
  IT : ∀ u v, (a ≤ u ∧ u ≤ N ∨ u ≤ b) → (a ≤ v ∧ v ≤ N ∨ v ≤ b) →
    D u v ≤ ‖posOf ℓ (dirOf N b a θ tL tR) b qb u - posOf ℓ (dirOf N b a θ tL tR) b qb v‖
  IX : ∀ u v, b ≤ u → u ≤ a → (a ≤ v ∧ v ≤ N ∨ v ≤ b) →
    ∀ w ∈ segment ℝ (posOf ℓ (dirOf N b a θ tL tR) b qb a) qb,
      D u v ≤ ‖posOf ℓ (dirOf N b a θ tL tR) b qb u - w‖ +
        ‖w - posOf ℓ (dirOf N b a θ tL tR) b qb v‖

namespace MGeom

variable {N : ℕ} {ℓ : ℕ → ℝ} (S : MGeom N ℓ)

/-- Edge directions. -/
noncomputable def dir : ℕ → ℝ := dirOf N S.b S.a S.θ S.tL S.tR

/-- Positions. -/
noncomputable def pos : ℕ → ℂ := posOf ℓ S.dir S.b S.qb

theorem pos_b : S.pos S.b = S.qb := posOf_base _ _ _ _

/-- `q_a = q_b + ∑_P`. -/
theorem pos_a : S.pos S.a = S.qb + polar S.c (S.tw + Real.pi) := by
  have h : S.pos S.a - S.pos S.b = ∑ k ∈ Ico S.b S.a, polar (ℓ k) (S.dir k) :=
    posOf_sub ℓ S.dir S.b S.qb S.hba.le
  rw [pos_b] at h
  have hs : ∑ k ∈ Ico S.b S.a, polar (ℓ k) (S.dir k) = ∑ k ∈ Ico S.b S.a, polar (ℓ k) (S.θ k) :=
    Finset.sum_congr rfl fun k hk => by
      rw [Finset.mem_Ico] at hk; rw [dir, dirOf_P hk.1 hk.2]
  rw [hs, S.hwin, ← polar_add_pi] at h
  rw [← h]; ring

theorem win : S.qb - S.pos S.a = polar S.c S.tw := by
  rw [pos_a, polar_add_pi]; ring

/-- The left chain: `q_i = q_a + (∑_{[a,i)} ℓ) e^{i t_L}` for `a ≤ i ≤ N`. -/
theorem pos_left {i : ℕ} (h1 : S.a ≤ i) (h2 : i ≤ N) :
    S.pos i = S.pos S.a + polar (∑ k ∈ Ico S.a i, ℓ k) S.tL := by
  have h : S.pos i - S.pos S.a = ∑ k ∈ Ico S.a i, polar (ℓ k) (S.dir k) :=
    posOf_sub ℓ S.dir S.b S.qb h1
  have hs : ∑ k ∈ Ico S.a i, polar (ℓ k) (S.dir k) = ∑ k ∈ Ico S.a i, polar (ℓ k) S.tL :=
    Finset.sum_congr rfl fun k hk => by
      rw [Finset.mem_Ico] at hk; rw [dir, dirOf_L hk.1 (by omega)]
  rw [hs, sum_polar_const] at h
  rw [← h]; ring

/-- The right chain: `q_i = q_b - (∑_{[i,b)} ℓ) e^{i t_R}` for `i ≤ b`. -/
theorem pos_right {i : ℕ} (h : i ≤ S.b) :
    S.pos i = S.qb - polar (∑ k ∈ Ico i S.b, ℓ k) S.tR := by
  have hh : S.pos S.b - S.pos i = ∑ k ∈ Ico i S.b, polar (ℓ k) (S.dir k) :=
    posOf_sub ℓ S.dir S.b S.qb h
  rw [pos_b] at hh
  have hs : ∑ k ∈ Ico i S.b, polar (ℓ k) (S.dir k) = ∑ k ∈ Ico i S.b, polar (ℓ k) S.tR :=
    Finset.sum_congr rfl fun k hk => by
      rw [Finset.mem_Ico] at hk
      rw [dir, dirOf_R S.hba S.haN.le (Or.inl hk.2)]
  rw [hs, sum_polar_const] at hh
  rw [← hh]; ring

/-- The apex from the right: `z = q_b - (ℓ_N + ∑_{[0,b)} ℓ) e^{i t_R}`. -/
theorem pos_N_right : S.pos N = S.qb - polar (ℓ N + ∑ k ∈ range S.b, ℓ k) S.tR := by
  rw [S.pos_left S.haN.le (le_refl _), S.pos_a]
  have := S.hclose
  rw [polar_add_pi, ← this]; ring

/-- The closing edge `q_N → q_0`. -/
theorem pos_close : S.pos 0 - S.pos N = polar (ℓ N) S.tR := by
  rw [S.pos_right (Nat.zero_le _), S.pos_N_right, ← Finset.range_eq_Ico]
  simp only [polar]; push_cast; ring

theorem θ_mono {i j : ℕ} (hi : S.b ≤ i) (hij : i ≤ j) (hj : j < S.a) : S.θ i ≤ S.θ j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_refl _
  | succ j hij ih => exact (ih (by omega)).trans (S.hturn j (by omega) hj).1

theorem θ_le_tw {i : ℕ} (hi : S.b ≤ i) (hia : i < S.a) : S.θ i ≤ S.tw :=
  (S.θ_mono hi (by omega : i ≤ S.a - 1) (by omega)).trans S.hwa.1

/-- P-edges: `q_u - q_b = ∑_{[b,u)} ℓ e^{iθ}`. -/
theorem pos_sub_b {u : ℕ} (hu : S.b ≤ u) (hua : u ≤ S.a) :
    S.pos u - S.pos S.b = ∑ k ∈ Ico S.b u, polar (ℓ k) (S.θ k) := by
  have h : S.pos u - S.pos S.b = ∑ k ∈ Ico S.b u, polar (ℓ k) (S.dir k) :=
    posOf_sub ℓ S.dir S.b S.qb hu
  rw [h]
  exact Finset.sum_congr rfl fun k hk => by
    rw [Finset.mem_Ico] at hk; rw [dir, dirOf_P hk.1 (by omega)]

theorem pos_sub_a {u : ℕ} (hu : S.b ≤ u) (hua : u ≤ S.a) :
    S.pos u - S.pos S.a = ∑ k ∈ Ico u S.a, polar (ℓ k) (S.θ k + Real.pi) := by
  have h : S.pos S.a - S.pos u = ∑ k ∈ Ico u S.a, polar (ℓ k) (S.dir k) :=
    posOf_sub ℓ S.dir S.b S.qb hua
  have h2 : ∑ k ∈ Ico u S.a, polar (ℓ k) (S.dir k) = ∑ k ∈ Ico u S.a, polar (ℓ k) (S.θ k) :=
    Finset.sum_congr rfl fun k hk => by
      rw [Finset.mem_Ico] at hk; rw [dir, dirOf_P (by omega) hk.2]
  simp only [polar_add_pi, Finset.sum_neg_distrib]
  rw [← h2, ← h]; ring

variable (hℓ : ∀ i, 0 ≤ ℓ i)
include hℓ

/-- **Cone at `q_a`**: every vertex of `P` is seen from `q_a` within `[t_w, θ_{a-1} + π]`. -/
theorem cone_a {u : ℕ} (hu : S.b ≤ u) (hua : u ≤ S.a) :
    ∃ r φ, 0 ≤ r ∧ φ ∈ Icc S.tw (S.θ (S.a - 1) + Real.pi) ∧
      S.pos u - S.pos S.a = polar r φ := by
  have hpi := Real.pi_pos
  have hwa := S.hwa; have hwb := S.hwb
  -- `u = a`
  rcases eq_or_lt_of_le hua with hua' | hua'
  · subst hua'
    exact ⟨0, S.tw, le_refl _, ⟨le_refl _, hwa.2⟩, by rw [sub_self, polar_zero]⟩
  -- representation R1: backwards from `a`
  have R1 := S.pos_sub_a hu hua
  -- `u = b`
  rcases eq_or_lt_of_le hu with hub | hub
  · subst hub
    refine ⟨S.c, S.tw, S.hc, ⟨le_refl _, hwa.2⟩, ?_⟩
    rw [pos_b, pos_a]; rw [polar_add_pi]; ring
  have hθu := S.θ_mono (le_refl _) hu (by omega : u < S.a)
  by_cases h1 : S.tw ≤ S.θ u + Real.pi
  · obtain ⟨ρ, γ, hρ, hγ, he⟩ := dir_between_sum (Ico u S.a) ℓ (fun k => S.θ k + Real.pi)
      (α := S.θ u + Real.pi) (β := S.θ (S.a - 1) + Real.pi)
      (by linarith [S.θ_mono hu (by omega : u ≤ S.a - 1) (by omega)])
      (by linarith [S.θ_le_tw hu hua' |>.trans' (le_refl _), hwa.1])
      (fun i _ => hℓ i)
      (fun i hi => by
        rw [Finset.mem_Ico] at hi
        exact ⟨by linarith [S.θ_mono hu hi.1 hi.2],
          by linarith [S.θ_mono (by omega) (by omega : i ≤ S.a - 1) (by omega)]⟩)
    exact ⟨ρ, γ, hρ, ⟨by linarith [hγ.1], hγ.2⟩, R1.trans he⟩
  · push_neg at h1
    -- representation R2: through `q_b`
    have R2 : S.pos u - S.pos S.a =
        polar S.c S.tw + ∑ k ∈ Ico S.b u, polar (ℓ k) (S.θ k + 2 * Real.pi) := by
      have := S.pos_sub_b hu hua
      simp only [polar_add_two_pi]
      rw [← this, pos_b, pos_a, polar_add_pi]; ring
    have hθu1 : S.θ (u - 1) ≤ S.θ u := S.θ_mono (by omega) (by omega) (by omega)
    obtain ⟨ρ, γ, hρ, hγ, he⟩ := dir_between_sum (Ico S.b u) ℓ (fun k => S.θ k + 2 * Real.pi)
      (α := S.θ S.b + 2 * Real.pi) (β := S.θ (u - 1) + 2 * Real.pi)
      (by linarith [S.θ_mono (le_refl _) (by omega : S.b ≤ u - 1) (by omega)])
      (by linarith [S.θ_mono (le_refl _) (by omega : S.b ≤ u - 1) (by omega)])
      (fun i _ => hℓ i)
      (fun i hi => by
        rw [Finset.mem_Ico] at hi
        exact ⟨by linarith [S.θ_mono (le_refl _) hi.1 (by omega)],
          by linarith [S.θ_mono hi.1 (by omega : i ≤ u - 1) (by omega)]⟩)
    obtain ⟨ρ2, φ2, hρ2, hφ2, he2⟩ := dir_between2 (α := S.tw) (β := γ) (r := S.c) (s := ρ)
      (by linarith [hγ.1]) (by linarith [hγ.2]) S.hc hρ
    have R2' : S.pos u - S.pos S.a = polar ρ2 φ2 := by rw [R2, he, he2]
    by_cases h2 : S.θ (u - 1) + 2 * Real.pi ≤ S.θ (S.a - 1) + Real.pi
    · exact ⟨ρ2, φ2, hρ2, ⟨hφ2.1, by linarith [hφ2.2, hγ.2]⟩, R2'⟩
    · push_neg at h2
      -- then R1 has an arc `< π` too; the two angles agree
      obtain ⟨ρ1, φ1, hρ1, hφ1, he1⟩ := dir_between_sum (Ico u S.a) ℓ (fun k => S.θ k + Real.pi)
        (α := S.θ u + Real.pi) (β := S.θ (S.a - 1) + Real.pi)
        (by linarith [S.θ_mono hu (by omega : u ≤ S.a - 1) (by omega)])
        (by linarith)
        (fun i _ => hℓ i)
        (fun i hi => by
          rw [Finset.mem_Ico] at hi
          exact ⟨by linarith [S.θ_mono hu hi.1 hi.2],
            by linarith [S.θ_mono (by omega) (by omega : i ≤ S.a - 1) (by omega)]⟩)
      have R1' : S.pos u - S.pos S.a = polar ρ1 φ1 := R1.trans he1
      rcases eq_or_lt_of_le hρ2 with h0 | hpos
      · refine ⟨0, S.tw, le_refl _, ⟨le_refl _, hwa.2⟩, ?_⟩
        rw [R2', ← h0, polar_zero, polar_zero]
      · have heq : φ2 = φ1 := polar_angle_eq hpos hρ1 (R2'.symm.trans R1')
          (by rw [abs_lt]; constructor <;> linarith [hφ1.1, hφ1.2, hφ2.1, hφ2.2, hγ.2])
        exact ⟨ρ2, φ2, hρ2, ⟨hφ2.1, by linarith [hφ1.2]⟩, R2'⟩

/-- **Cone at `q_b`**: every vertex of `P` is seen from `q_b` within `[θ_b + 2π, t_w + π]`. -/
theorem cone_b {u : ℕ} (hu : S.b ≤ u) (hua : u ≤ S.a) :
    ∃ r φ, 0 ≤ r ∧ φ ∈ Icc (S.θ S.b + 2 * Real.pi) (S.tw + Real.pi) ∧
      S.pos u - S.pos S.b = polar r φ := by
  have hpi := Real.pi_pos
  have hwa := S.hwa; have hwb := S.hwb
  rcases eq_or_lt_of_le hu with hub | hub
  · subst hub
    exact ⟨0, S.θ S.b + 2 * Real.pi, le_refl _, ⟨le_refl _, by linarith⟩,
      by rw [sub_self, polar_zero]⟩
  rcases eq_or_lt_of_le hua with hua' | hua'
  · subst hua'
    refine ⟨S.c, S.tw + Real.pi, S.hc, ⟨by linarith, le_refl _⟩, ?_⟩
    rw [pos_b, pos_a]; ring
  have R1 : S.pos u - S.pos S.b = ∑ k ∈ Ico S.b u, polar (ℓ k) (S.θ k + 2 * Real.pi) := by
    simp only [polar_add_two_pi]; exact S.pos_sub_b hu hua
  have hθu1 : S.θ (u - 1) ≤ S.θ u := S.θ_mono (by omega) (by omega) (by omega)
  by_cases h1 : S.θ (u - 1) ≤ S.tw - Real.pi
  · obtain ⟨ρ, γ, hρ, hγ, he⟩ := dir_between_sum (Ico S.b u) ℓ (fun k => S.θ k + 2 * Real.pi)
      (α := S.θ S.b + 2 * Real.pi) (β := S.θ (u - 1) + 2 * Real.pi)
      (by linarith [S.θ_mono (le_refl _) (by omega : S.b ≤ u - 1) (by omega)])
      (by linarith)
      (fun i _ => hℓ i)
      (fun i hi => by
        rw [Finset.mem_Ico] at hi
        exact ⟨by linarith [S.θ_mono (le_refl _) hi.1 (by omega)],
          by linarith [S.θ_mono hi.1 (by omega : i ≤ u - 1) (by omega)]⟩)
    exact ⟨ρ, γ, hρ, ⟨hγ.1, by linarith [hγ.2]⟩, R1.trans he⟩
  · push_neg at h1
    have R2 : S.pos u - S.pos S.b =
        polar S.c (S.tw + Real.pi) + ∑ k ∈ Ico u S.a, polar (ℓ k) (S.θ k + Real.pi) := by
      rw [← S.pos_sub_a hu hua, pos_b, pos_a]; ring
    obtain ⟨ρ, γ, hρ, hγ, he⟩ := dir_between_sum (Ico u S.a) ℓ (fun k => S.θ k + Real.pi)
      (α := S.θ u + Real.pi) (β := S.θ (S.a - 1) + Real.pi)
      (by linarith [S.θ_mono hu (by omega : u ≤ S.a - 1) (by omega)])
      (by linarith [S.θ_le_tw (by omega : S.b ≤ S.a - 1) (by omega)])
      (fun i _ => hℓ i)
      (fun i hi => by
        rw [Finset.mem_Ico] at hi
        exact ⟨by linarith [S.θ_mono hu hi.1 hi.2],
          by linarith [S.θ_mono (by omega) (by omega : i ≤ S.a - 1) (by omega)]⟩)
    obtain ⟨ρ2, φ2, hρ2, hφ2, he2⟩ := dir_between2 (α := γ) (β := S.tw + Real.pi) (r := ρ)
      (s := S.c) (by linarith [hγ.2, S.θ_le_tw (by omega : S.b ≤ S.a - 1) (by omega)])
      (by linarith [hγ.1]) hρ S.hc
    have R2' : S.pos u - S.pos S.b = polar ρ2 φ2 := by rw [R2, he, add_comm, he2]
    by_cases h2 : S.θ S.b + 2 * Real.pi ≤ S.θ u + Real.pi
    · exact ⟨ρ2, φ2, hρ2, ⟨by linarith [hφ2.1, hγ.1], hφ2.2⟩, R2'⟩
    · push_neg at h2
      obtain ⟨ρ1, φ1, hρ1, hφ1, he1⟩ := dir_between_sum (Ico S.b u) ℓ
        (fun k => S.θ k + 2 * Real.pi) (α := S.θ S.b + 2 * Real.pi)
        (β := S.θ (u - 1) + 2 * Real.pi)
        (by linarith [S.θ_mono (le_refl _) (by omega : S.b ≤ u - 1) (by omega)])
        (by linarith)
        (fun i _ => hℓ i)
        (fun i hi => by
          rw [Finset.mem_Ico] at hi
          exact ⟨by linarith [S.θ_mono (le_refl _) hi.1 (by omega)],
            by linarith [S.θ_mono hi.1 (by omega : i ≤ u - 1) (by omega)]⟩)
      have R1' : S.pos u - S.pos S.b = polar ρ1 φ1 := R1.trans he1
      rcases eq_or_lt_of_le hρ2 with h0 | hpos
      · refine ⟨0, S.tw + Real.pi, le_refl _, ⟨by linarith, le_refl _⟩, ?_⟩
        rw [R2', ← h0, polar_zero, polar_zero]
      · have heq : φ2 = φ1 := polar_angle_eq hpos hρ1 (R2'.symm.trans R1')
          (by rw [abs_lt]; constructor <;> linarith [hφ1.1, hφ1.2, hφ2.1, hφ2.2, hγ.1])
        exact ⟨ρ2, φ2, hρ2, ⟨by linarith [hφ1.1], hφ2.2⟩, R2'⟩

/-- **Cone of `T` at `q_a`**. -/
theorem tcone_a {v : ℕ} (hv : S.a ≤ v ∧ v ≤ N ∨ v ≤ S.b) :
    ∃ r ψ, 0 ≤ r ∧ ψ ∈ Icc S.tL S.tw ∧ S.pos v - S.pos S.a = polar r ψ := by
  rcases hv with ⟨h1, h2⟩ | h
  · refine ⟨∑ k ∈ Ico S.a v, ℓ k, S.tL, Finset.sum_nonneg fun k _ => hℓ k, ⟨le_refl _, S.hLw.1⟩,
      ?_⟩
    rw [S.pos_left h1 h2]; ring
  · have hw0 := S.win
    have hc0 := S.hclose
    have hpr := S.pos_right h
    set sR := ∑ k ∈ Ico v S.b, ℓ k with hsR
    set pR := ℓ N + ∑ k ∈ range S.b, ℓ k with hpR
    set pL := ∑ k ∈ Ico S.a N, ℓ k with hpL
    have hsR0 : 0 ≤ sR := Finset.sum_nonneg fun k _ => hℓ k
    have hpL0 : 0 ≤ pL := Finset.sum_nonneg fun k _ => hℓ k
    have hsRp : sR ≤ pR := by
      have : sR ≤ ∑ k ∈ range S.b, ℓ k := by
        rw [Finset.range_eq_Ico]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left (Nat.zero_le _))
          (fun k _ _ => hℓ k)
      linarith [hℓ N]
    have hdiff : S.pos v - S.pos S.a = polar pL S.tL + polar (pR - sR) S.tR := by
      rw [hpr, show S.qb = S.pos S.a + polar S.c S.tw by rw [← hw0]; ring, ← hc0]
      simp only [polar]; push_cast; ring
    rcases eq_or_lt_of_le (hsR0.trans hsRp) with h0 | hpos
    · have hs0 : sR = 0 := by linarith
      have hp0 : pR = 0 := by linarith
      rw [hs0, hp0, sub_zero, polar_zero, add_zero] at hdiff
      exact ⟨pL, S.tL, hpL0, ⟨le_refl _, S.hLw.1⟩, hdiff⟩
    · set τ := 1 - sR / pR with hτ
      have hτ0 : 0 ≤ τ := by rw [hτ, sub_nonneg, div_le_one hpos]; exact hsRp
      have hτ1 : τ ≤ 1 := by rw [hτ]; linarith [div_nonneg hsR0 hpos.le]
      obtain ⟨r, ψ, hr, hψ, he⟩ := dir_between2 (α := S.tL) (β := S.tw) (r := (1 - τ) * pL)
        (s := τ * S.c) S.hLw.1 (by linarith [S.hLw.2]) (mul_nonneg (by linarith) hpL0)
        (mul_nonneg hτ0 S.hc)
      refine ⟨r, ψ, hr, hψ, ?_⟩
      rw [hdiff, ← he]
      have e1 : τ * pR = pR - sR := by rw [hτ]; field_simp
      rw [← polar_smul, ← polar_smul, ← hc0]
      have : polar (pR - sR) S.tR = ((τ : ℝ) : ℂ) * polar pR S.tR := by
        rw [polar_smul, e1]
      rw [this]; push_cast; ring

/-- **Cone of `T` at `q_b`**. -/
theorem tcone_b {v : ℕ} (hv : S.a ≤ v ∧ v ≤ N ∨ v ≤ S.b) :
    ∃ r ψ, 0 ≤ r ∧ ψ ∈ Icc (S.tw + Real.pi) (S.tR + Real.pi) ∧
      S.pos v - S.pos S.b = polar r ψ := by
  rcases hv with ⟨h1, h2⟩ | h
  · set sL := ∑ k ∈ Ico S.a v, ℓ k with hsL
    set pL := ∑ k ∈ Ico S.a N, ℓ k with hpL
    set pR := ℓ N + ∑ k ∈ range S.b, ℓ k with hpR
    have hsL0 : 0 ≤ sL := Finset.sum_nonneg fun k _ => hℓ k
    have hpR0 : 0 ≤ pR := add_nonneg (hℓ N) (Finset.sum_nonneg fun k _ => hℓ k)
    have hsLp : sL ≤ pL := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Ico_subset_Ico_right h2) (fun k _ _ => hℓ k)
    have hdiff : S.pos v - S.pos S.b = polar S.c (S.tw + Real.pi) + polar sL S.tL := by
      rw [S.pos_left h1 h2, pos_b, S.pos_a]; ring
    rcases eq_or_lt_of_le (hsL0.trans hsLp) with h0 | hpos
    · have hs0 : sL = 0 := by linarith
      rw [hs0, polar_zero, add_zero] at hdiff
      exact ⟨S.c, S.tw + Real.pi, S.hc, ⟨le_refl _, by linarith [S.hwR]⟩, hdiff⟩
    · set σ := sL / pL with hσ
      have hσ0 : 0 ≤ σ := div_nonneg hsL0 hpos.le
      have hσ1 : σ ≤ 1 := (div_le_one hpos).2 hsLp
      obtain ⟨r, ψ, hr, hψ, he⟩ := dir_between2 (α := S.tw + Real.pi) (β := S.tR + Real.pi)
        (r := (1 - σ) * S.c) (s := σ * pR) (by linarith [S.hwR])
        (by linarith [S.hLR, S.hLw.1]) (mul_nonneg (by linarith) S.hc) (mul_nonneg hσ0 hpR0)
      refine ⟨r, ψ, hr, hψ, ?_⟩
      rw [hdiff, ← he, ← polar_smul, ← polar_smul, polar_add_pi, polar_add_pi]
      have hc := S.hclose
      have e1 : σ * pL = sL := by rw [hσ]; field_simp
      have : polar sL S.tL = ((σ : ℝ) : ℂ) * polar pL S.tL := by rw [polar_smul, e1]
      rw [this]
      have hc' : polar pR S.tR = polar S.c S.tw - polar pL S.tL := by rw [← hc]; ring
      rw [hc']; push_cast; ring
  · refine ⟨∑ k ∈ Ico v S.b, ℓ k, S.tR + Real.pi, Finset.sum_nonneg fun k _ => hℓ k,
      ⟨by linarith [S.hwR], le_refl _⟩, ?_⟩
    rw [S.pos_right h, pos_b, polar_add_pi]; ring

omit hℓ in
/-- The direction sequence of the final polygon. -/
noncomputable def θfin (i : ℕ) : ℝ := if i < S.b then S.tR - 2 * Real.pi else S.dir i

end MGeom

namespace MState

variable {N : ℕ} {ℓ : ℕ → ℝ} {D : ℕ → ℕ → ℝ} (S : MState N ℓ D)

theorem IX' {u v : ℕ} (hu : S.b ≤ u) (hua : u ≤ S.a) (hv : S.a ≤ v ∧ v ≤ N ∨ v ≤ S.b)
    {w : ℂ} (hw : w ∈ segment ℝ (S.pos S.a) (S.pos S.b)) :
    D u v ≤ ‖S.pos u - w‖ + ‖w - S.pos v‖ := by
  rw [MGeom.pos_b] at hw
  exact S.IX u v hu hua hv w hw

end MState

/-- A **convex majorant** in direction form: edges, turns in `[0, π]`, domination. -/
structure IsMajorant (N : ℕ) (ℓ : ℕ → ℝ) (D : ℕ → ℕ → ℝ) (q : ℕ → ℂ) (θ : ℕ → ℝ) : Prop where
  edge : ∀ i < N, q (i + 1) - q i = polar (ℓ i) (θ i)
  close : q 0 - q N = polar (ℓ N) (θ N)
  turn : ∀ i < N, θ i ≤ θ (i + 1) ∧ θ (i + 1) ≤ θ i + Real.pi
  turnN : θ 0 + Real.pi ≤ θ N ∧ θ N ≤ θ 0 + 2 * Real.pi
  dom : ∀ u ≤ N, ∀ v ≤ N, D u v ≤ ‖q u - q v‖

namespace MState

variable {N : ℕ} {ℓ : ℕ → ℝ} {D : ℕ → ℕ → ℝ} (S : MState N ℓ D)

/-- **Finish**: convex at both window ends, the state is a convex majorant. -/
theorem finish (hℓ : ∀ i, 0 ≤ ℓ i) (hDs : ∀ u v, D u v = D v u)
    (ha : S.θ (S.a - 1) ≤ S.tL) (hb : S.tR ≤ S.θ S.b + 2 * Real.pi) :
    IsMajorant N ℓ D S.pos S.θfin := by
  have hpi := Real.pi_pos
  have hba := S.hba; have haN := S.haN
  have hwa := S.hwa; have hwb := S.hwb; have hLw := S.hLw; have hwR := S.hwR; have hLR := S.hLR
  have dP : ∀ i, S.b ≤ i → i < S.a → S.θfin i = S.θ i := fun i h1 h2 => by
    unfold MGeom.θfin; rw [if_neg (by omega), MGeom.dir, dirOf_P h1 h2]
  have dL : ∀ i, S.a ≤ i → i < N → S.θfin i = S.tL := fun i h1 h2 => by
    unfold MGeom.θfin; rw [if_neg (by omega), MGeom.dir, dirOf_L h1 h2]
  have dR : ∀ i, i < S.b → S.θfin i = S.tR - 2 * Real.pi := fun i h => by
    unfold MGeom.θfin; rw [if_pos h]
  have dN : S.θfin N = S.tR := by
    unfold MGeom.θfin; rw [if_neg (by omega), MGeom.dir, dirOf_R hba haN.le (Or.inr rfl)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have := posOf_succ ℓ S.dir S.b S.qb i
    rw [show posOf ℓ S.dir S.b S.qb = S.pos from rfl] at this
    rw [this]
    unfold MGeom.θfin
    split_ifs with h
    · rw [MGeom.dir, dirOf_R hba haN.le (Or.inl h), polar_sub_two_pi]
    · rfl
  · rw [S.pos_close, dN]
  · intro i hi
    by_cases h1 : i + 1 < S.b
    · rw [dR i (by omega), dR (i + 1) h1]; constructor <;> linarith
    by_cases h2 : i + 1 = S.b
    · rw [dR i (by omega), h2, dP S.b (le_refl _) hba]
      constructor <;> linarith
    by_cases h3 : i + 1 < S.a
    · rw [dP i (by omega) (by omega), dP (i + 1) (by omega) h3]
      exact S.hturn i (by omega) h3
    by_cases h4 : i + 1 = S.a
    · rw [dP i (by omega) (by omega), h4, dL S.a (le_refl _) haN,
        show i = S.a - 1 by omega]
      constructor <;> linarith
    by_cases h5 : i + 1 < N
    · rw [dL i (by omega) (by omega), dL (i + 1) (by omega) h5]; constructor <;> linarith
    · have hiN : i + 1 = N := by omega
      rw [dL i (by omega) (by omega), hiN, dN]; constructor <;> linarith
  · rw [dN]
    rcases Nat.eq_zero_or_pos S.b with hb0 | hbpos
    · rw [dP 0 (by omega) (by omega)]
      rw [hb0] at hwb hb
      constructor <;> linarith
    · rw [dR 0 hbpos]; constructor <;> linarith
  · -- domination
    have hP : ∀ u ≤ N, (S.b ≤ u ∧ u ≤ S.a) ∨ (S.a ≤ u ∧ u ≤ N ∨ u ≤ S.b) := fun u hu => by
      omega
    have cross : ∀ u v, S.b ≤ u → u ≤ S.a → (S.a ≤ v ∧ v ≤ N ∨ v ≤ S.b) →
        D u v ≤ ‖S.pos u - S.pos v‖ := by
      intro u v hu hua hv
      obtain ⟨r, φ, hr, hφ, hX⟩ := S.cone_a hℓ hu hua
      obtain ⟨r', ψ, hr', hψ, hW⟩ := S.tcone_a hℓ hv
      obtain ⟨s, φ', hs, hφ', hXB⟩ := S.cone_b hℓ hu hua
      obtain ⟨s', ψ', hs', hψ', hWB⟩ := S.tcone_b hℓ hv
      obtain ⟨w, hw, heq⟩ := window_cross (A := S.pos S.a) (B := S.pos S.b) (X := S.pos u)
        (W := S.pos v) S.hc (by rw [MGeom.pos_b, ← S.win]; ring) hr (by rw [← hX]; ring) hr'
        (by rw [← hW]; ring) hψ.2 hφ.1 (by linarith [hφ.2, hψ.1]) hs (by rw [← hXB]; ring) hs'
        (by rw [← hWB]; ring) hφ'.2 hψ'.1 (by linarith [hψ'.2, hφ'.1])
      rw [← heq]
      exact S.IX' hu hua hv hw
    intro u hu v hv
    rcases hP u hu with hu' | hu' <;> rcases hP v hv with hv' | hv'
    · exact S.IP u v hu'.1 hu'.2 hv'.1 hv'.2
    · exact cross u v hu'.1 hu'.2 hv'
    · rw [hDs, norm_sub_rev]; exact cross v u hv'.1 hv'.2 hu'
    · exact S.IT u v hu' hv'

end MState

end CapsetPaper.PartII.Maj

end
