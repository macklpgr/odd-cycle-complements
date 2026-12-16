/-
Adapted on 16 Dec 2026 for Lean 4.24 from Tejasvi Singh Tomar's
euclidean-prices-tensors-graphs, anc/lean, 9f03cecf86ec89d913babc70d65d04c19db5d66b.
Apache License 2.0. See upstream/LICENSE. Changes described in README.md.
-/
import CapsetPaper.Metric.Proof.ConeGeod
import CapsetPaper.Metric.Proof.SphComp

/-!
# Berestovskii's theorem, `⇐`: cones over CAT(1) spaces are CAT(0)

`cone_CAT0_of_CAT1`: if `Z` is CAT(1) with `diam Z ≤ π`, every model `K` of `C(Z)` is CAT(0).
Geodesics: `cone_isGeodesic`.  CN: for `x = tu`, `y = sv`, `z = rw` and any midpoint `m = ρ m̃`
of `y, z`, with `A = d(u,v)`, `B = d(u,w)`, `θ = d(v,w)`, `δ = d(u, m̃)`, CN is equivalent to
(`cn_of_key`) `ρ² = (s² + r² + 2sr cos θ)/4` and `2ρ cos δ ≥ s cos A + r cos B`.  These are
proved by cases (`cone_midpoint_key`):
* a radius is `0`, or `θ = π` (the midpoint is on the radial path);
* `θ < π`: the planar point `ρ e^{ia}` (`a = d(v, m̃)`) is the midpoint of `s` and `r e^{iθ}`
  (parallelogram identity), `d(v,m̃) + d(m̃,w) = θ`, so `m̃` lies on a geodesic `σ` from `v` to
  `w`; then the spherical Stewart inequality (`cat1_sph_stewart`, perimeter `< 2π`) or planar
  bounds (perimeter `≥ 2π`).
-/

section

namespace CapsetPaper.Geom

open Set

universe u v

theorem coneDist_sq {Z : Type*} [MetricSpace Z] {t t' : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t') (u u' : Z) :
    coneDist t u t' u' ^ 2 = t ^ 2 + t' ^ 2 - 2 * t * t' * Real.cos (dist u u') := by
  unfold coneDist
  rw [Real.sq_sqrt]
  have := Real.cos_le_one (dist u u')
  nlinarith [sq_nonneg (t - t'), mul_nonneg ht ht']

/-- The CN inequality from the key relations. -/
theorem cn_of_key {t s r ρ θ A B δ : ℝ} (ht : 0 ≤ t)
    (hρ2 : ρ ^ 2 = (s ^ 2 + r ^ 2 + 2 * s * r * Real.cos θ) / 4)
    (hkey : s * Real.cos A + r * Real.cos B ≤ 2 * ρ * Real.cos δ) :
    t ^ 2 + ρ ^ 2 - 2 * t * ρ * Real.cos δ ≤
      (t ^ 2 + s ^ 2 - 2 * t * s * Real.cos A) / 2 + (t ^ 2 + r ^ 2 - 2 * t * r * Real.cos B) / 2 -
        (s ^ 2 + r ^ 2 - 2 * s * r * Real.cos θ) / 4 := by
  have := mul_le_mul_of_nonneg_left hkey ht
  nlinarith

theorem cos_le_neg_cos_of_ge_pi_sub {x y : ℝ} (_hx0 : 0 ≤ x) (hxπ : x ≤ Real.pi) (hy : y ≤ Real.pi)
    (hxy : Real.pi ≤ x + y) : Real.cos y ≤ -Real.cos x := by
  rw [← Real.cos_pi_sub]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) hy (by linarith)

theorem eq_zero_of_cos_eq_one {x : ℝ} (hx0 : 0 ≤ x) (hxπ : x ≤ Real.pi) (h : Real.cos x = 1) :
    x = 0 :=
  Real.injOn_cos ⟨hx0, hxπ⟩ ⟨le_refl _, Real.pi_pos.le⟩ (by rw [h, Real.cos_zero])

/-! ### The key relations, case by case (real algebra) -/

/-- Case `s = 0`. -/
theorem key_s0 {r ρ A B δ b : ℝ} (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hb0 : 0 ≤ b) (hbπ : b ≤ Real.pi)
    (h1 : ρ ^ 2 = r ^ 2 / 4) (h2 : ρ ^ 2 + r ^ 2 - 2 * ρ * r * Real.cos b = r ^ 2 / 4)
    (hbδ : b = 0 → δ = B) :
    0 * Real.cos A + r * Real.cos B ≤ 2 * ρ * Real.cos δ := by
  have hρr : ρ = r / 2 := by nlinarith [sq_nonneg (ρ - r / 2), sq_nonneg (ρ + r / 2)]
  subst hρr
  rcases eq_or_lt_of_le hr with hr0 | hrpos
  · subst hr0; norm_num
  · have hcb : Real.cos b = 1 := by
      have : r ^ 2 * (1 - Real.cos b) = 0 := by nlinarith
      have := (mul_eq_zero.1 this).resolve_left (by positivity)
      linarith
    rw [hbδ (eq_zero_of_cos_eq_one hb0 hbπ hcb)]
    linarith

/-- Case `θ = π`, positive radii. -/
theorem key_pi {s r ρ a b A B δ : ℝ} (hs : 0 < s) (hr : 0 < r) (hρ : 0 ≤ ρ) (ha0 : 0 ≤ a)
    (haπ : a ≤ Real.pi) (hb0 : 0 ≤ b) (hbπ : b ≤ Real.pi) (hA0 : 0 ≤ A) (hAπ : A ≤ Real.pi)
    (hBπ : B ≤ Real.pi) (hab : Real.pi ≤ a + b) (hAB : Real.pi ≤ A + B)
    (h1 : s ^ 2 + ρ ^ 2 - 2 * s * ρ * Real.cos a = (s + r) ^ 2 / 4)
    (h2 : ρ ^ 2 + r ^ 2 - 2 * ρ * r * Real.cos b = (s + r) ^ 2 / 4)
    (haδ : a = 0 → δ = A) (hbδ : b = 0 → δ = B) :
    ρ ^ 2 = (s - r) ^ 2 / 4 ∧ s * Real.cos A + r * Real.cos B ≤ 2 * ρ * Real.cos δ := by
  have hcb : Real.cos b ≤ -Real.cos a := cos_le_neg_cos_of_ge_pi_sub ha0 haπ hbπ (by linarith)
  have hρr : 0 ≤ ρ * r := mul_nonneg hρ hr.le
  have hsa := Real.sin_sq_add_cos_sq a
  have hsq : 2 * (ρ - (s - r) * Real.cos a / 2) ^ 2 + (s - r) ^ 2 * Real.sin a ^ 2 / 2 ≤ 0 := by
    nlinarith [mul_le_mul_of_nonneg_left hcb hρr]
  have hA : 0 ≤ (ρ - (s - r) * Real.cos a / 2) ^ 2 := sq_nonneg _
  have hB' : 0 ≤ (s - r) ^ 2 * Real.sin a ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have e1 : (ρ - (s - r) * Real.cos a / 2) ^ 2 = 0 := by linarith
  have e2 : (s - r) ^ 2 * Real.sin a ^ 2 = 0 := by linarith
  have hρeq : ρ = (s - r) * Real.cos a / 2 := by
    have := pow_eq_zero_iff (n := 2) two_ne_zero |>.1 e1; linarith
  have hcos2 : Real.cos a ^ 2 = 1 - Real.sin a ^ 2 := by linarith
  have hρ2 : ρ ^ 2 = (s - r) ^ 2 / 4 := by
    rw [hρeq]
    have : (s - r) ^ 2 * Real.cos a ^ 2 = (s - r) ^ 2 := by rw [hcos2]; linarith
    nlinarith [this]
  refine ⟨hρ2, ?_⟩
  have hABc : Real.cos B ≤ -Real.cos A := cos_le_neg_cos_of_ge_pi_sub hA0 hAπ hBπ (by linarith)
  rcases eq_or_lt_of_le hρ with hρ0 | hρpos
  · rw [← hρ0] at hρeq ⊢
    have hsr : s = r := by
      by_contra hne
      have hsin : Real.sin a ^ 2 = 0 :=
        (mul_eq_zero.1 e2).resolve_left (pow_ne_zero 2 (sub_ne_zero.2 hne))
      have hcos : Real.cos a = 0 := by
        have : (s - r) * Real.cos a = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne)
      rw [hsin, hcos] at hsa; norm_num at hsa
    subst hsr
    nlinarith
  · have hne : s ≠ r := by
      intro h; rw [h, sub_self, zero_mul, zero_div] at hρeq; linarith
    have hsin : Real.sin a ^ 2 = 0 :=
      (mul_eq_zero.1 e2).resolve_left (pow_ne_zero 2 (sub_ne_zero.2 hne))
    have hcos1 : Real.cos a ^ 2 = 1 := by linarith
    have hrAB := mul_le_mul_of_nonneg_left hABc hr.le
    have hsAB := mul_le_mul_of_nonneg_left hABc hs.le
    rcases sq_eq_one_iff.1 hcos1 with hc | hc
    · rw [haδ (eq_zero_of_cos_eq_one ha0 haπ hc)]
      rw [hρeq, hc]
      linarith
    · have hcbe : Real.cos b = 1 := by
        rw [hc] at hcb
        have hρpos' : 0 < ρ * r := mul_pos hρpos hr
        have hρval : ρ = (r - s) / 2 := by rw [hρeq, hc]; ring
        have hb1 := Real.cos_le_one b
        -- from `h2` with `ρ = (r - s)/2`: `ρ r (1 - cos b) = 0`
        have e : ρ * r * (1 - Real.cos b) = 0 := by
          rw [hρval] at h2 ⊢; linear_combination (1 / 2 : ℝ) * h2
        have := (mul_eq_zero.1 e).resolve_left hρpos'.ne'
        linarith
      rw [hbδ (eq_zero_of_cos_eq_one hb0 hbπ hcbe)]
      rw [hρeq, hc]
      linarith

/-- Case `θ < π`, positive radii: the planar midpoint relations. -/
theorem key_lt_planar {s r ρ θ a b : ℝ} (hs : 0 < s) (hr : 0 < r) (hρ : 0 ≤ ρ) (hθ0 : 0 ≤ θ)
    (hθlt : θ < Real.pi) (ha0 : 0 ≤ a) (haπ : a ≤ Real.pi) (hb0 : 0 ≤ b) (hbπ : b ≤ Real.pi)
    (tθab : θ ≤ a + b) (taθb : a ≤ θ + b)
    (h1 : s ^ 2 + ρ ^ 2 - 2 * s * ρ * Real.cos a = (s ^ 2 + r ^ 2 - 2 * s * r * Real.cos θ) / 4)
    (h2 : ρ ^ 2 + r ^ 2 - 2 * ρ * r * Real.cos b = (s ^ 2 + r ^ 2 - 2 * s * r * Real.cos θ) / 4) :
    0 < ρ ∧ ρ * Real.cos a = (s + r * Real.cos θ) / 2 ∧ ρ * Real.sin a = r * Real.sin θ / 2 ∧
      a ≤ θ ∧ b = θ - a := by
  have hcb : Real.cos b ≤ Real.cos (θ - a) := by
    rw [← Real.cos_abs (θ - a)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hbπ (abs_le.2 ⟨by linarith, by linarith⟩)
  have hρr : 0 ≤ ρ * r := mul_nonneg hρ hr.le
  have hcosd : Real.cos (θ - a) = Real.cos θ * Real.cos a + Real.sin θ * Real.sin a :=
    Real.cos_sub θ a
  have hsa := Real.sin_sq_add_cos_sq a
  have hsθ := Real.sin_sq_add_cos_sq θ
  have hslack : 0 ≤ ρ * r * (Real.cos (θ - a) - Real.cos b) := mul_nonneg hρr (by linarith)
  have hXW : (ρ * Real.cos a - (s + r * Real.cos θ) / 2) ^ 2 +
      (ρ * Real.sin a - r * Real.sin θ / 2) ^ 2 + ρ * r * (Real.cos (θ - a) - Real.cos b) = 0 := by
    have e : (ρ * Real.cos a - (s + r * Real.cos θ) / 2) ^ 2 +
        (ρ * Real.sin a - r * Real.sin θ / 2) ^ 2 + ρ * r * (Real.cos (θ - a) - Real.cos b) =
        (s ^ 2 + ρ ^ 2 - 2 * s * ρ * Real.cos a) / 2 + (ρ ^ 2 + r ^ 2 - 2 * ρ * r * Real.cos b) / 2
          - (s ^ 2 + r ^ 2 - 2 * s * r * Real.cos θ) / 4 := by
      rw [hcosd]
      linear_combination ρ ^ 2 * hsa + (r ^ 2 / 4) * hsθ
    rw [e, h1, h2]; ring
  have hX := sq_nonneg (ρ * Real.cos a - (s + r * Real.cos θ) / 2)
  have hW := sq_nonneg (ρ * Real.sin a - r * Real.sin θ / 2)
  have eX : (ρ * Real.cos a - (s + r * Real.cos θ) / 2) ^ 2 = 0 := by linarith
  have eW : (ρ * Real.sin a - r * Real.sin θ / 2) ^ 2 = 0 := by linarith
  have eS : ρ * r * (Real.cos (θ - a) - Real.cos b) = 0 := by linarith
  have hρcos : ρ * Real.cos a = (s + r * Real.cos θ) / 2 := by
    have := pow_eq_zero_iff (n := 2) two_ne_zero |>.1 eX; linarith
  have hρsin : ρ * Real.sin a = r * Real.sin θ / 2 := by
    have := pow_eq_zero_iff (n := 2) two_ne_zero |>.1 eW; linarith
  have hρpos : 0 < ρ := by
    rcases eq_or_lt_of_le hρ with h0 | h0
    · exfalso
      rw [← h0, zero_mul] at hρcos hρsin
      have hsinθ : Real.sin θ = 0 := by nlinarith
      rcases eq_or_lt_of_le hθ0 with hθz | hθpos
      · rw [← hθz, Real.cos_zero] at hρcos; linarith
      · have := Real.sin_pos_of_pos_of_lt_pi hθpos hθlt; linarith
    · exact h0
  have hcbe : Real.cos b = Real.cos (θ - a) := by
    have := (mul_eq_zero.1 eS).resolve_left (mul_pos hρpos hr).ne'
    linarith
  have hρsinθa : 2 * ρ * Real.sin (θ - a) = s * Real.sin θ := by
    rw [Real.sin_sub]
    linear_combination (2 * Real.sin θ) * hρcos - (2 * Real.cos θ) * hρsin
  have hle : a ≤ θ := by
    rcases eq_or_lt_of_le hθ0 with hθz | hθpos
    · rw [← hθz, Real.sin_zero] at hρsin
      have hρs0 : ρ * Real.sin a = 0 := by linarith
      have hsina : Real.sin a = 0 := (mul_eq_zero.1 hρs0).resolve_left hρpos.ne'
      have hcosa : 0 < Real.cos a := by
        rw [← hθz, Real.cos_zero] at hρcos
        nlinarith
      rcases eq_or_lt_of_le ha0 with h | h
      · linarith
      · exfalso
        rcases lt_or_eq_of_le haπ with h' | h'
        · have := Real.sin_pos_of_pos_of_lt_pi h h'; linarith
        · rw [h', Real.cos_pi] at hcosa; linarith
    · have hsθpos := Real.sin_pos_of_pos_of_lt_pi hθpos hθlt
      have hsinpos : 0 < Real.sin (θ - a) := by
        have h0 : 0 < 2 * ρ * Real.sin (θ - a) := by rw [hρsinθa]; positivity
        by_contra hneg
        push_neg at hneg
        have := mul_nonpos_of_nonneg_of_nonpos (by positivity : (0 : ℝ) ≤ 2 * ρ) hneg
        linarith
      by_contra hge
      push_neg at hge
      have := Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith : θ - a ≤ 0) (by linarith)
      linarith
  refine ⟨hρpos, hρcos, hρsin, hle, ?_⟩
  exact Real.injOn_cos ⟨hb0, hbπ⟩ ⟨by linarith, by linarith⟩ hcbe

/-- Case `θ < π`: the inequality, given the planar relations, `a + b = θ`, and the spherical
Stewart inequality (when the perimeter is `< 2π`). -/
theorem key_lt_ineq {s r ρ θ a A B δ : ℝ} (hs : 0 < s) (hr : 0 < r) (hρ : 0 < ρ) (hθ0 : 0 < θ)
    (hθlt : θ < Real.pi) (ha0 : 0 ≤ a) (_hale : a ≤ θ) (_hA0 : 0 ≤ A) (hAπ : A ≤ Real.pi)
    (_hB0 : 0 ≤ B) (hBπ : B ≤ Real.pi) (hδ0 : 0 ≤ δ) (tδA : δ ≤ A + a) (tδB : δ ≤ B + (θ - a))
    (hρcos : ρ * Real.cos a = (s + r * Real.cos θ) / 2)
    (hρsin : ρ * Real.sin a = r * Real.sin θ / 2)
    (hSS : A + B + θ < 2 * Real.pi →
      Real.sin θ * Real.cos δ ≥ Real.sin (θ - a) * Real.cos A + Real.sin a * Real.cos B) :
    s * Real.cos A + r * Real.cos B ≤ 2 * ρ * Real.cos δ := by
  have hsa := Real.sin_sq_add_cos_sq a
  have hsθ := Real.sin_sq_add_cos_sq θ
  have hsθpos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθlt
  have hρsinθa : 2 * ρ * Real.sin (θ - a) = s * Real.sin θ := by
    rw [Real.sin_sub]
    linear_combination (2 * Real.sin θ) * hρcos - (2 * Real.cos θ) * hρsin
  by_cases hper : A + B + θ < 2 * Real.pi
  · have hss := hSS hper
    have h2 := mul_le_mul_of_nonneg_left hss (by positivity : (0 : ℝ) ≤ 2 * ρ)
    have e1 : 2 * ρ * (Real.sin (θ - a) * Real.cos A + Real.sin a * Real.cos B) =
        Real.sin θ * (s * Real.cos A + r * Real.cos B) := by
      linear_combination (Real.cos A) * hρsinθa + (2 * Real.cos B) * hρsin
    have key : Real.sin θ * (s * Real.cos A + r * Real.cos B) ≤
        Real.sin θ * (2 * ρ * Real.cos δ) := by
      calc Real.sin θ * (s * Real.cos A + r * Real.cos B)
          = 2 * ρ * (Real.sin (θ - a) * Real.cos A + Real.sin a * Real.cos B) := e1.symm
        _ ≤ 2 * ρ * (Real.sin θ * Real.cos δ) := h2
        _ = Real.sin θ * (2 * ρ * Real.cos δ) := by ring
    exact le_of_mul_le_mul_left key hsθpos
  · push_neg at hper
    have hcosAθ : Real.cos B ≤ Real.cos (A + θ) := by
      have e : Real.cos (A + θ) = Real.cos (2 * Real.pi - (A + θ)) := by
        rw [Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi]; ring
      rw [e]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) hBπ (by linarith)
    have hcosBθ : Real.cos A ≤ Real.cos (B + θ) := by
      have e : Real.cos (B + θ) = Real.cos (2 * Real.pi - (B + θ)) := by
        rw [Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi]; ring
      rw [e]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) hAπ (by linarith)
    have h2ρ : (0 : ℝ) ≤ 2 * ρ := by positivity
    by_cases hi : A + a ≤ Real.pi
    · have hcd : Real.cos (A + a) ≤ Real.cos δ := Real.cos_le_cos_of_nonneg_of_le_pi hδ0 hi tδA
      have e : 2 * ρ * Real.cos (A + a) = s * Real.cos A + r * Real.cos (A + θ) := by
        rw [Real.cos_add, Real.cos_add]
        linear_combination (2 * Real.cos A) * hρcos - (2 * Real.sin A) * hρsin
      have := mul_le_mul_of_nonneg_left hcd h2ρ
      nlinarith
    · by_cases hii : B + (θ - a) ≤ Real.pi
      · have hcd : Real.cos (B + (θ - a)) ≤ Real.cos δ :=
          Real.cos_le_cos_of_nonneg_of_le_pi hδ0 hii tδB
        have hcB : Real.cos B = Real.cos (B + θ) * Real.cos θ + Real.sin (B + θ) * Real.sin θ := by
          rw [← Real.cos_sub]; ring_nf
        have e : 2 * ρ * Real.cos (B + (θ - a)) = s * Real.cos (B + θ) + r * Real.cos B := by
          rw [show B + (θ - a) = (B + θ) - a by ring, Real.cos_sub]
          linear_combination (2 * Real.cos (B + θ)) * hρcos + (2 * Real.sin (B + θ)) * hρsin +
            (-r) * hcB
        have := mul_le_mul_of_nonneg_left hcd h2ρ
        rw [e] at this
        nlinarith
      · push_neg at hi hii
        have hcA : Real.cos A ≤ -Real.cos a := cos_le_neg_cos_of_ge_pi_sub ha0 (by linarith) hAπ
          (by linarith)
        have hcB : Real.cos B ≤ -Real.cos (θ - a) :=
          cos_le_neg_cos_of_ge_pi_sub (by linarith) (by linarith) hBπ (by linarith)
        have e : s * Real.cos a + r * Real.cos (θ - a) = 2 * ρ := by
          rw [Real.cos_sub]
          linear_combination (-2 * Real.cos a) * hρcos - (2 * Real.sin a) * hρsin + (2 * ρ) * hsa
        have hcd : -1 ≤ Real.cos δ := Real.neg_one_le_cos δ
        nlinarith [mul_le_mul_of_nonneg_left hcA hs.le, mul_le_mul_of_nonneg_left hcB hr.le]

section Cone

variable {Z : Type*} [MetricSpace Z]

/-- **The key relations** for a midpoint `m = ρ m̃` of `y = s v` and `z = r w`, seen from `u`. -/
theorem cone_midpoint_key (hZ1 : IsCAT1 Z) (hZ : DiamLePi Z) {u v w mt : Z} {s r ρ : ℝ}
    (hs : 0 ≤ s) (hr : 0 ≤ r) (hρ : 0 ≤ ρ)
    (h1 : s ^ 2 + ρ ^ 2 - 2 * s * ρ * Real.cos (dist v mt) =
      (s ^ 2 + r ^ 2 - 2 * s * r * Real.cos (dist v w)) / 4)
    (h2 : ρ ^ 2 + r ^ 2 - 2 * ρ * r * Real.cos (dist mt w) =
      (s ^ 2 + r ^ 2 - 2 * s * r * Real.cos (dist v w)) / 4) :
    ρ ^ 2 = (s ^ 2 + r ^ 2 + 2 * s * r * Real.cos (dist v w)) / 4 ∧
      s * Real.cos (dist u v) + r * Real.cos (dist u w) ≤ 2 * ρ * Real.cos (dist u mt) := by
  have hθ0 : 0 ≤ dist v w := dist_nonneg
  have hθπ : dist v w ≤ Real.pi := hZ _ _
  have ha0 : 0 ≤ dist v mt := dist_nonneg
  have haπ : dist v mt ≤ Real.pi := hZ _ _
  have hb0 : 0 ≤ dist mt w := dist_nonneg
  have hbπ : dist mt w ≤ Real.pi := hZ _ _
  have hA0 : 0 ≤ dist u v := dist_nonneg
  have hAπ : dist u v ≤ Real.pi := hZ _ _
  have hB0 : 0 ≤ dist u w := dist_nonneg
  have hBπ : dist u w ≤ Real.pi := hZ _ _
  have hδ0 : 0 ≤ dist u mt := dist_nonneg
  have tθab : dist v w ≤ dist v mt + dist mt w := dist_triangle v mt w
  have taθb : dist v mt ≤ dist v w + dist mt w := by
    have := dist_triangle v w mt; rw [dist_comm w mt] at this; linarith
  have tbθa : dist mt w ≤ dist v w + dist v mt := by
    have := dist_triangle mt v w; rw [dist_comm mt v] at this; linarith
  have tAB : dist v w ≤ dist u v + dist u w := by
    have := dist_triangle v u w; rw [dist_comm v u] at this; linarith
  have tδA : dist u mt ≤ dist u v + dist v mt := dist_triangle u v mt
  have tδB : dist u mt ≤ dist u w + dist mt w := by
    have := dist_triangle u w mt; rw [dist_comm w mt] at this; linarith
  have haδ : dist v mt = 0 → dist u mt = dist u v := fun h => by
    rw [← dist_eq_zero.1 h]
  have hbδ : dist mt w = 0 → dist u mt = dist u w := fun h => by
    rw [dist_eq_zero.1 h]
  rcases eq_or_lt_of_le hs with hs0 | hspos
  · subst hs0
    have h1' : ρ ^ 2 = r ^ 2 / 4 := by nlinarith
    refine ⟨by rw [h1']; ring, key_s0 hr hρ hb0 hbπ h1' (by nlinarith) hbδ⟩
  rcases eq_or_lt_of_le hr with hr0 | hrpos
  · subst hr0
    have h1' : ρ ^ 2 = s ^ 2 / 4 := by nlinarith
    refine ⟨by rw [h1']; ring, ?_⟩
    have := key_s0 (A := dist u w) (B := dist u v) hs hρ ha0 haπ h1' (by nlinarith) haδ
    linarith
  rcases eq_or_lt_of_le hθπ with hθe | hθlt
  · rw [hθe, Real.cos_pi] at h1 h2 ⊢
    have h1' : s ^ 2 + ρ ^ 2 - 2 * s * ρ * Real.cos (dist v mt) = (s + r) ^ 2 / 4 := by
      rw [h1]; ring
    have h2' : ρ ^ 2 + r ^ 2 - 2 * ρ * r * Real.cos (dist mt w) = (s + r) ^ 2 / 4 := by
      rw [h2]; ring
    obtain ⟨hρ2, hk⟩ := key_pi hspos hrpos hρ ha0 haπ hb0 hbπ hA0 hAπ hBπ (by linarith)
      (by linarith) h1' h2' haδ hbδ
    exact ⟨by rw [hρ2]; ring, hk⟩
  · obtain ⟨hρpos, hρcos, hρsin, hale, hbeq⟩ :=
      key_lt_planar hspos hrpos hρ hθ0 hθlt ha0 haπ hb0 hbπ tθab taθb h1 h2
    have hρ2 : ρ ^ 2 = (s ^ 2 + r ^ 2 + 2 * s * r * Real.cos (dist v w)) / 4 := by
      have hsa := Real.sin_sq_add_cos_sq (dist v mt)
      have hsθ := Real.sin_sq_add_cos_sq (dist v w)
      have : ρ ^ 2 = (ρ * Real.cos (dist v mt)) ^ 2 + (ρ * Real.sin (dist v mt)) ^ 2 := by
        linear_combination (-ρ ^ 2) * hsa
      rw [this, hρcos, hρsin]
      linear_combination (r ^ 2 / 4) * hsθ
    refine ⟨hρ2, ?_⟩
    rcases eq_or_lt_of_le hθ0 with hθz | hθpos
    · -- `θ = 0`: `v = w = m̃`
      have hvw : v = w := dist_eq_zero.1 hθz.symm
      have ha' : dist v mt = 0 := le_antisymm (by linarith) ha0
      rw [haδ ha', ← hvw]
      rw [← hθz, Real.cos_zero] at hρcos
      rw [ha', Real.cos_zero] at hρcos
      have hρv : ρ = (s + r) / 2 := by linarith
      rw [hρv]; linarith
    · -- `m̃` lies on a geodesic from `v` to `w`
      have hSS : dist u v + dist u w + dist v w < 2 * Real.pi →
          Real.sin (dist v w) * Real.cos (dist u mt) ≥
            Real.sin (dist v w - dist v mt) * Real.cos (dist u v) +
              Real.sin (dist v mt) * Real.cos (dist u w) := by
        intro hper
        obtain ⟨c₁, hc₁⟩ := hZ1.1 v mt (by linarith)
        obtain ⟨c₂, hc₂⟩ := hZ1.1 mt w (by linarith)
        have hσ := hc₁.concat hc₂ (by rw [hbeq]; ring)
        have hss := cat1_sph_stewart hZ1 hσ hθpos hθlt hper ⟨ha0, hale⟩
        have hσa : (if dist v mt ≤ dist v mt then c₁ (dist v mt) else c₂ (dist v mt - dist v mt)) = mt := by
          rw [if_pos (le_refl _)]; exact hc₁.2.1
        rw [hσa] at hss
        exact hss
      rw [hbeq] at tδB
      exact key_lt_ineq hspos hrpos hρpos hθpos hθlt ha0 hale hA0 hAπ hB0 hBπ hδ0 tδA tδB
        hρcos hρsin hSS

end Cone

/-- **Berestovskii's theorem, `⇐`** [BH, II.3.14]: the Euclidean cone over a CAT(1) space of
diameter `≤ π` is CAT(0). -/
theorem cone_CAT0_of_CAT1 {Z : Type u} [MetricSpace Z] {K : Type v} [MetricSpace K]
    {ι : ℝ → Z → K} (hZ1 : IsCAT1 Z) (hZ : DiamLePi Z) (hι : IsEuclideanCone ι) : IsCAT0 K := by
  refine ⟨cone_isGeodesic hZ1.1 hZ hι, ?_⟩
  intro x y z m hm
  obtain ⟨t, ht, uu, rfl⟩ := (Set.eq_univ_iff_forall.1 hι.2) x
  obtain ⟨s, hs, v, rfl⟩ := (Set.eq_univ_iff_forall.1 hι.2) y
  obtain ⟨r, hr, w, rfl⟩ := (Set.eq_univ_iff_forall.1 hι.2) z
  obtain ⟨ρ, hρ, mt, rfl⟩ := (Set.eq_univ_iff_forall.1 hι.2) m
  obtain ⟨hm1, hm2⟩ := hm
  have d_yz := hι.1 s r v w hs hr
  have d_ym := hι.1 s ρ v mt hs hρ
  have d_mz := hι.1 ρ r mt w hρ hr
  have d_xm := hι.1 t ρ uu mt ht hρ
  have d_xy := hι.1 t s uu v ht hs
  have d_xz := hι.1 t r uu w ht hr
  have e1 : s ^ 2 + ρ ^ 2 - 2 * s * ρ * Real.cos (dist v mt) =
      (s ^ 2 + r ^ 2 - 2 * s * r * Real.cos (dist v w)) / 4 := by
    rw [← coneDist_sq hs hρ, ← coneDist_sq hs hr, ← d_ym, ← d_yz, hm1]; ring
  have e2 : ρ ^ 2 + r ^ 2 - 2 * ρ * r * Real.cos (dist mt w) =
      (s ^ 2 + r ^ 2 - 2 * s * r * Real.cos (dist v w)) / 4 := by
    rw [← coneDist_sq hρ hr, ← coneDist_sq hs hr, ← d_mz, ← d_yz, hm2]; ring
  obtain ⟨hρ2, hkey⟩ := cone_midpoint_key (u := uu) hZ1 hZ hs hr hρ e1 e2
  rw [d_xm, d_xy, d_xz, d_yz, coneDist_sq ht hρ, coneDist_sq ht hs, coneDist_sq ht hr,
    coneDist_sq hs hr]
  exact cn_of_key ht hρ2 hkey

end CapsetPaper.Geom

end

#print axioms CapsetPaper.Geom.cone_CAT0_of_CAT1
