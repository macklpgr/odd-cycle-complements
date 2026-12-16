module

public import CapsetPaper.PartII.Prop810

/-!
# Proposition 10.4: the reduction to planar convex polygons

* `PolygonMaj`: polygonal majorization (vertex form of Reshetnyak's theorem): every closed polygon
  `x₀ … x_N` in a CAT(0) space has a convex planar polygon with the same sides and larger vertex
  distances.  Proved in `PartII/Maj/Main.lean`.
* `Fk_identity`: `m² (2 L_m ∑_{u,v} λ_u λ_v d(u,v) − E_d) = F_k(d)` for the probability vector
  `λ^{(k)}` (display (gr:eq:Fk), written with ordered pairs).
* `Fk_mono`: `F_k` decreases when the non-sides grow and the sides are fixed.
* `prop_10_4_of_maj`: Proposition 10.4 from `PolygonMaj` ("By the signs of the coefficients,
  `F_k(d) ≥ F_k(|y_u y_v|)` …").
-/

@[expose] public section

namespace CapsetPaper.PartII

open Finset

universe v

/-- **Polygonal majorization** (vertex form of Reshetnyak's majorization theorem): for every closed
polygon `x₀, …, x_N` in a CAT(0) space there is a convex planar polygon `p` (`IsConvexPolygon`)
with `|p_i p_{i+1}| = d(x_i, x_{i+1})` and `d(x_u, x_v) ≤ |p_u p_v|` for all `u, v`. -/
def PolygonMaj : Prop :=
  ∀ (Y : Type v) [MetricSpace Y], Geom.IsCAT0 Y → ∀ (N : ℕ) (x : Fin (N + 1) → Y),
    ∃ p : Fin (N + 1) → ℝ × ℝ, IsConvexPolygon p ∧
      (∀ i, eucl (p i) (p (finRotate (N + 1) i)) = dist (x i) (x (finRotate (N + 1) i))) ∧
      ∀ u w, dist (x u) (x w) ≤ eucl (p u) (p w)

/-- The probability vector `λ^{(k)}`: mass `1/(2m+3)` at `k`, `(m+1)/(m(2m+3))` elsewhere. -/
noncomputable def lamk (m : ℕ) (k u : Fin (2 * m + 1)) : ℝ :=
  if u = k then 1 / (2 * m + 3) else (m + 1) / (m * (2 * m + 3))

theorem lamk_mem {m : ℕ} (hm : 1 ≤ m) (k : Fin (2 * m + 1)) :
    lamk m k ∈ probVec (Fin (2 * m + 1)) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  refine ⟨fun u => ?_, ?_⟩
  · unfold lamk
    split_ifs
    · positivity
    · positivity
  · have hsplit : ∀ u, lamk m k u = ((m + 1) / (m * (2 * m + 3)) : ℝ) +
        (if u = k then ((1 / (2 * m + 3) - (m + 1) / (m * (2 * m + 3))) : ℝ) else 0) := by
      intro u; unfold lamk; split_ifs <;> ring
    rw [Finset.sum_congr rfl fun u _ => hsplit u, Finset.sum_add_distrib, Finset.sum_ite_eq',
      if_pos (Finset.mem_univ _), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    field_simp
    ring

open Fin.NatCast in
/-- The sides `∑_i d(i, i+1)` are the offset sum `T_1`. -/
theorem sides_eq_offSum {m : ℕ} (d : Fin (2 * m + 1) → Fin (2 * m + 1) → ℝ) :
    ∑ i, d i (finRotate (2 * m + 1) i) = offSum d 1 := by
  unfold offSum
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [finRotate_apply]

/-- **Display (gr:eq:Fk)**, with ordered pairs: `m² (2 L_m ∑_{u,v} λ_u λ_v d(u,v) − E_d) = F_k(d)`. -/
theorem Fk_identity {m : ℕ} (hm : 1 ≤ m) {d : Fin (2 * m + 1) → Fin (2 * m + 1) → ℝ}
    (hd : IsPseudometric d) (k : Fin (2 * m + 1)) :
    (m : ℝ) ^ 2 * (2 * Lm m * ∑ u, ∑ w, lamk m k u * lamk m k w * d u w -
      edgeSum (cycleCompl (2 * m + 1)) d) = Fk m d k := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set α : ℝ := 1 / (2 * m + 3)
  set β : ℝ := (m + 1) / (m * (2 * m + 3))
  have hl : ∀ u, lamk m k u = β + (if u = k then α - β else 0) := by
    intro u; unfold lamk; split_ifs <;> ring
  -- the double sum
  set Ssum : ℝ := ∑ u, ∑ w, d u w
  set R : ℝ := ∑ w, d k w
  have hR' : ∑ u, d u k = R := Finset.sum_congr rfl fun u _ => hd.symm u k
  have hQ : ∑ u, ∑ w, lamk m k u * lamk m k w * d u w =
      β ^ 2 * Ssum + 2 * β * (α - β) * R := by
    have hpt : ∀ u w, lamk m k u * lamk m k w * d u w =
        β ^ 2 * d u w + β * (α - β) * (if u = k then d u w else 0) +
          β * (α - β) * (if w = k then d u w else 0) +
          (α - β) ^ 2 * (if u = k then (if w = k then d u w else 0) else 0) := by
      intro u w
      rw [hl u, hl w]
      split_ifs with h1 h2 h2 <;> ring
    have h1 : ∑ u, ∑ w, (if u = k then d u w else 0) = R := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rfl
    have h2 : ∑ u, ∑ w, (if w = k then d u w else 0) = R := by
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      exact hR'
    have h3 : ∑ u, ∑ w, (if u = k then (if w = k then d u w else 0) else 0) = 0 := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      exact hd.self_eq_zero k
    rw [Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => hpt u w]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [h1, h2, h3]
    ring
  -- the edge sum and the sides
  have hn3 : 3 ≤ 2 * m + 1 := by omega
  have hE : edgeSum (cycleCompl (2 * m + 1)) d = (Ssum - 2 * offSum d 1) / 2 := by
    rw [edgeSum_eq_half _ hd, sum_adj_eq hn3 hd, ← sum_sum_eq_offSum]
  unfold Fk
  rw [hQ, hE, sides_eq_offSum]
  unfold Lm
  simp only [α, β]
  field_simp
  ring

/-- **Signs of the coefficients**: with equal sides and larger distances, `F_k` decreases. -/
theorem Fk_mono {m : ℕ} (hm : 1 ≤ m) {d e : Fin (2 * m + 1) → Fin (2 * m + 1) → ℝ}
    (hside : ∀ i, d i (finRotate (2 * m + 1) i) = e i (finRotate (2 * m + 1) i))
    (hle : ∀ u w, d u w ≤ e u w) (k : Fin (2 * m + 1)) : Fk m e k ≤ Fk m d k := by
  have hm' : (0 : ℝ) ≤ (m : ℝ) - 1 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hS : ∑ i, d i (finRotate (2 * m + 1) i) = ∑ i, e i (finRotate (2 * m + 1) i) :=
    Finset.sum_congr rfl fun i _ => hside i
  have hE : edgeSum (cycleCompl (2 * m + 1)) d ≤ edgeSum (cycleCompl (2 * m + 1)) e := by
    unfold edgeSum
    refine Finset.sum_le_sum fun x _ => ?_
    induction x using Sym2.ind with
    | h u w =>
      simp only [Sym2.lift_mk]
      linarith [hle u w, hle w u]
  have hR : ∑ w, d k w ≤ ∑ w, e k w := Finset.sum_le_sum fun w _ => hle k w
  unfold Fk
  rw [hS]
  nlinarith [mul_le_mul_of_nonneg_left hR hm']

/-- **Proposition 10.4** from polygonal majorization. -/
theorem prop_10_4_of_maj (hmaj : PolygonMaj.{v}) : Proposition_10_4.{v} := by
  intro m hm hplanar Y _ hY x
  obtain ⟨p, hconv, hside, hdom⟩ := hmaj Y hY (2 * m) x
  obtain ⟨k, hk⟩ := hplanar p hconv
  set d : Fin (2 * m + 1) → Fin (2 * m + 1) → ℝ := fun u w => dist (x u) (x w) with hd_def
  have hd : IsPseudometric d :=
    ⟨fun _ => dist_self _, fun _ _ => dist_comm _ _, fun _ _ _ => dist_triangle _ _ _⟩
  have hm1 : 1 ≤ m := by omega
  have hmono := Fk_mono hm1 (d := d) (e := fun u w => eucl (p u) (p w))
    (fun i => (hside i).symm) hdom k
  have hFk : 0 ≤ Fk m d k := hk.trans hmono
  rw [← Fk_identity hm1 hd k] at hFk
  have hm2 : (0 : ℝ) < (m : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    positivity
  have h1 : edgeSum (cycleCompl (2 * m + 1)) d ≤
      2 * Lm m * ∑ u, ∑ w, lamk m k u * lamk m k w * d u w := by
    have := (mul_nonneg_iff_of_pos_left hm2).1 hFk
    linarith
  have hLm : 0 ≤ Lm m := by
    unfold Lm
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    apply div_nonneg
    · apply mul_nonneg (by linarith) (by positivity)
    · positivity
  have h2 := le_Cq d (lamk_mem hm1 k)
  calc edgeSum (cycleCompl (2 * m + 1)) (fun u w => dist (x u) (x w))
      = edgeSum (cycleCompl (2 * m + 1)) d := rfl
    _ ≤ 2 * Lm m * ∑ u, ∑ w, lamk m k u * lamk m k w * d u w := h1
    _ = Lm m * (2 * ∑ u, ∑ w, lamk m k u * lamk m k w * d u w) := by ring
    _ ≤ Lm m * Cq d := mul_le_mul_of_nonneg_left h2 hLm

end CapsetPaper.PartII

end
