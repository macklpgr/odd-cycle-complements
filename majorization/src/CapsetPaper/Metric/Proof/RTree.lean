/-
Adapted on 16 Dec 2026 for Lean 4.24 from Tejasvi Singh Tomar's
euclidean-prices-tensors-graphs, anc/lean, 9f03cecf86ec89d913babc70d65d04c19db5d66b.
Apache License 2.0. See upstream/LICENSE. Changes described in README.md.
-/
import CapsetPaper.Metric.Proof.CAT0Basic

/-!
# Metric trees are CAT(0)

`RTree_CAT0_proof : RTree_CAT0` [BH, II.1.15] for the B–H definition `IsRTree`.

* `eq_of_dist_add_eq`: in a uniquely geodesic space, a point `w` with
  `d(u,w) + d(w,v) = d(u,v)` lies on the geodesic from `u` to `v`, at parameter `d(u,w)`
  (concatenate geodesics `[u,w]`, `[w,v]` and use uniqueness).
* Tripod: for `x, y, z`, let `s₀` be the largest parameter where the geodesics from `x` to `y` and
  to `z` agree, and `o` the common point.  The two segments `[y,o]`, `[o,z]` meet only at `o`, so
  by the tree axiom `o ∈ [y,z]`.
* CN: with `P = d(y,o)`, `Q = d(o,z)`, `d(x,m) ≤ s₀ + |P - (P+Q)/2|` for the midpoint `m` of
  `[y,z]`, and `(s₀ + |P-Q|/2)² ≤ ½(s₀+P)² + ½(s₀+Q)² - ¼(P+Q)²`.
-/

section

namespace CapsetPaper.Geom

open Set

universe u

variable {X : Type*} [MetricSpace X]

/-- **Concatenation**: if `d(u,w) + d(w,v) = d(u,v)`, geodesic paths `u → w`, `w → v` concatenate
to a geodesic path `u → v`. -/
theorem IsGeodesicPath.concat {c₁ c₂ : ℝ → X} {u w v : X} (h₁ : IsGeodesicPath c₁ u w)
    (h₂ : IsGeodesicPath c₂ w v) (hw : dist u w + dist w v = dist u v) :
    IsGeodesicPath (fun s => if s ≤ dist u w then c₁ s else c₂ (s - dist u w)) u v := by
  set a := dist u w with ha
  set L := dist u v with hL
  have ha0 : 0 ≤ a := dist_nonneg
  have hb0 : 0 ≤ dist w v := dist_nonneg
  refine ⟨?_, ?_, ?_⟩
  · show (if (0 : ℝ) ≤ a then c₁ 0 else c₂ (0 - a)) = u
    rw [if_pos ha0]; exact h₁.1
  · show (if L ≤ a then c₁ L else c₂ (L - a)) = v
    by_cases hLa : L ≤ a
    · have hwv : dist w v = 0 := by linarith
      have hwv' : w = v := dist_eq_zero.1 hwv
      have hLa' : L = a := by linarith
      rw [if_pos hLa, hLa', ← hwv']; exact h₁.2.1
    · rw [if_neg hLa]
      have : L - a = dist w v := by linarith
      rw [this]; exact h₂.2.1
  · -- cross distances
    have mixed : ∀ s t : ℝ, s ∈ Icc (0 : ℝ) L → t ∈ Icc (0 : ℝ) L → s ≤ a → ¬ t ≤ a →
        dist (c₁ s) (c₂ (t - a)) = |s - t| := by
      intro s t hs ht hsa hta
      push_neg at hta
      have hsI : s ∈ Icc (0 : ℝ) a := ⟨hs.1, hsa⟩
      have htI : t - a ∈ Icc (0 : ℝ) (dist w v) := ⟨by linarith, by linarith [ht.2]⟩
      have d1 : dist (c₁ s) w = a - s := h₁.dist_end hsI
      have d2 : dist w (c₂ (t - a)) = t - a := h₂.dist_start htI
      have d3 : dist u (c₁ s) = s := h₁.dist_start hsI
      have d4 : dist (c₂ (t - a)) v = dist w v - (t - a) := h₂.dist_end htI
      have up : dist (c₁ s) (c₂ (t - a)) ≤ t - s := by
        have := dist_triangle (c₁ s) w (c₂ (t - a)); linarith
      have lo : t - s ≤ dist (c₁ s) (c₂ (t - a)) := by
        have h1 := dist_triangle u (c₁ s) v
        have h2 := dist_triangle (c₁ s) (c₂ (t - a)) v
        linarith
      rw [abs_of_nonpos (by linarith)]; linarith
    intro s hs t ht
    by_cases hsa : s ≤ a <;> by_cases hta : t ≤ a
    · simp only [hsa, hta, ite_true]
      exact h₁.2.2 s ⟨hs.1, hsa⟩ t ⟨ht.1, hta⟩
    · simp only [hsa, hta, ite_true, ite_false]
      exact mixed s t hs ht hsa hta
    · simp only [hsa, hta, ite_true, ite_false]
      rw [dist_comm, abs_sub_comm]
      exact mixed t s ht hs hta hsa
    · simp only [hsa, hta, ite_false]
      push_neg at hsa hta
      rw [h₂.2.2 (s - a) ⟨by linarith, by linarith [hs.2]⟩ (t - a) ⟨by linarith, by linarith [ht.2]⟩]
      ring_nf

/-- In a uniquely geodesic space, a point `w` with `d(u,w) + d(w,v) = d(u,v)` lies on every
geodesic path `c` from `u` to `v`, at parameter `d(u,w)`. -/
theorem eq_of_dist_add_eq (hU : IsUniquelyGeodesic X) {c : ℝ → X} {u v w : X}
    (hc : IsGeodesicPath c u v) (hw : dist u w + dist w v = dist u v) : c (dist u w) = w := by
  obtain ⟨c₁, h₁⟩ := hU.1 u w
  obtain ⟨c₂, h₂⟩ := hU.1 w v
  have h₃ := h₁.concat h₂ hw
  have hmem : dist u w ∈ Icc (0 : ℝ) (dist u v) := ⟨dist_nonneg, by linarith [dist_nonneg (x := w) (y := v)]⟩
  have := hU.2 u v c _ hc h₃ hmem
  rw [this]
  simp only [le_refl, ite_true]
  exact h₁.2.1

/-- A point of `geodSeg u v` satisfies `d(u,w) + d(w,v) = d(u,v)`. -/
theorem dist_add_of_mem_geodSeg {u v w : X} (hw : w ∈ geodSeg u v) :
    dist u w + dist w v = dist u v := by
  obtain ⟨c, hc, s, hs, rfl⟩ := hw
  rw [hc.dist_start hs, hc.dist_end hs]; ring

/-- In a uniquely geodesic space, `d(u,w) + d(w,v) = d(u,v)` implies `w ∈ geodSeg u v`. -/
theorem mem_geodSeg_of_dist_add (hU : IsUniquelyGeodesic X) {u v w : X}
    (hw : dist u w + dist w v = dist u v) : w ∈ geodSeg u v := by
  obtain ⟨c, hc⟩ := hU.1 u v
  exact ⟨c, hc, dist u w, ⟨dist_nonneg, by linarith [dist_nonneg (x := w) (y := v)]⟩,
    eq_of_dist_add_eq hU hc hw⟩

/-- **Metric trees are CAT(0)** [BH, II.1.15]. -/
theorem RTree_CAT0_proof : RTree_CAT0.{u} := by
  intro X _ hT
  obtain ⟨hU, hax⟩ := hT
  refine ⟨hU.1, ?_⟩
  intro x y z m hm
  obtain ⟨cy, hcy⟩ := hU.1 x y
  obtain ⟨cz, hcz⟩ := hU.1 x z
  set M := min (dist x y) (dist x z) with hM
  have hM0 : 0 ≤ M := le_min dist_nonneg dist_nonneg
  -- the agreement set and its largest point
  set S := Icc (0 : ℝ) M ∩ (fun s => dist (cy s) (cz s)) ⁻¹' {0} with hS
  have hcont : ContinuousOn (fun s => dist (cy s) (cz s)) (Icc 0 M) := by
    have hy : ContinuousOn cy (Icc 0 M) := by
      refine (LipschitzOnWith.of_dist_le_mul (K := 1) fun s hs t ht => ?_).continuousOn
      rw [hcy.2.2 s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩ t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩,
        NNReal.coe_one, one_mul, Real.dist_eq]
    have hz : ContinuousOn cz (Icc 0 M) := by
      refine (LipschitzOnWith.of_dist_le_mul (K := 1) fun s hs t ht => ?_).continuousOn
      rw [hcz.2.2 s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩ t ⟨ht.1, ht.2.trans (min_le_right _ _)⟩,
        NNReal.coe_one, one_mul, Real.dist_eq]
    exact (continuous_dist).comp_continuousOn (hy.prodMk hz)
  have hSc : IsCompact S :=
    isCompact_Icc.of_isClosed_subset (hcont.preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_singleton) inter_subset_left
  have h0S : (0 : ℝ) ∈ S := by
    refine ⟨⟨le_refl _, hM0⟩, ?_⟩
    simp only [mem_preimage, mem_singleton_iff, hcy.1, hcz.1, dist_self]
  have hs0S := hSc.sInf_mem ⟨0, h0S⟩
  have hs0S' := hSc.sSup_mem ⟨0, h0S⟩
  set s₀ := sSup S with hs₀
  obtain ⟨hs₀I, hs₀eq⟩ := hs0S'
  simp only [mem_preimage, mem_singleton_iff] at hs₀eq
  have hyo : cy s₀ = cz s₀ := dist_eq_zero.1 hs₀eq
  set o := cy s₀ with ho
  have hs₀y : s₀ ∈ Icc (0 : ℝ) (dist x y) := ⟨hs₀I.1, hs₀I.2.trans (min_le_left _ _)⟩
  have hs₀z : s₀ ∈ Icc (0 : ℝ) (dist x z) := ⟨hs₀I.1, hs₀I.2.trans (min_le_right _ _)⟩
  have dxo : dist x o = s₀ := hcy.dist_start hs₀y
  have doy : dist o y = dist x y - s₀ := hcy.dist_end hs₀y
  have doz : dist o z = dist x z - s₀ := by rw [hyo]; exact hcz.dist_end hs₀z
  -- the two segments `[y,o]`, `[o,z]` meet only at `o`
  have hinter : geodSeg y o ∩ geodSeg o z = {o} := by
    ext w
    simp only [mem_inter_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hw1, hw2⟩
      have e1 := dist_add_of_mem_geodSeg hw1
      have e2 := dist_add_of_mem_geodSeg hw2
      rw [dist_comm y w, dist_comm y o, doy, dist_comm w o] at e1
      rw [doz] at e2
      have hσ : dist x w = s₀ + dist o w := by
        have t1 := dist_triangle x o w
        have t2 := dist_triangle x w y
        rw [dxo] at t1
        linarith
      have hwy : dist x w + dist w y = dist x y := by linarith
      have hwz : dist x w + dist w z = dist x z := by linarith
      have hw_y : cy (dist x w) = w := eq_of_dist_add_eq hU hcy hwy
      have hw_z : cz (dist x w) = w := eq_of_dist_add_eq hU hcz hwz
      have hmemS : dist x w ∈ S := by
        refine ⟨⟨dist_nonneg, le_min (by linarith [dist_nonneg (x := w) (y := y)])
          (by linarith [dist_nonneg (x := w) (y := z)])⟩, ?_⟩
        simp only [mem_preimage, mem_singleton_iff, hw_y, hw_z, dist_self]
      have hle : dist x w ≤ s₀ := le_csSup hSc.bddAbove hmemS
      have : dist o w = 0 := le_antisymm (by linarith) dist_nonneg
      exact (dist_eq_zero.1 this).symm
    · rintro rfl
      refine ⟨mem_geodSeg_of_dist_add hU (by rw [dist_self, add_zero]),
        mem_geodSeg_of_dist_add hU (by rw [dist_self, zero_add])⟩
  -- the tree axiom: `o ∈ [y, z]`
  have hunion := hax o y z hinter
  have hoyz : o ∈ geodSeg y z := by
    rw [← hunion]
    exact Or.inl (mem_geodSeg_of_dist_add hU (by rw [dist_self, add_zero]))
  have hP := dist_add_of_mem_geodSeg hoyz
  -- the midpoint `m` and `o` on the geodesic `[y, z]`
  obtain ⟨g, hg⟩ := hU.1 y z
  obtain ⟨hm1, hm2⟩ := hm
  have hmg : g (dist y m) = m := eq_of_dist_add_eq hU hg (by rw [hm1, hm2]; ring)
  have hog : g (dist y o) = o := eq_of_dist_add_eq hU hg hP
  have hyo_le : dist y o ≤ dist y z := by
    have := dist_nonneg (x := o) (y := z); linarith
  have hym_le : dist y m ≤ dist y z := by
    have := dist_nonneg (x := y) (y := z); rw [hm1]; linarith
  have hdom : dist o m = |dist y o - dist y m| := by
    have := hg.2.2 (dist y o) ⟨dist_nonneg, hyo_le⟩ (dist y m) ⟨dist_nonneg, hym_le⟩
    rwa [hog, hmg] at this
  have hxm : dist x m ≤ s₀ + |dist y o - dist y m| := by
    have := dist_triangle x o m
    rw [dxo, hdom] at this
    exact this
  -- arithmetic, with `P = d(y,o)`, `Q = d(o,z)`
  have hP0 : 0 ≤ dist y o := dist_nonneg
  have hQ0 : 0 ≤ dist o z := dist_nonneg
  have hxy : dist x y = s₀ + dist y o := by rw [dist_comm y o, doy]; ring
  have hxz : dist x z = s₀ + dist o z := by rw [doz]; ring
  have hyz : dist y z = dist y o + dist o z := hP.symm
  rw [hm1, hyz] at hxm
  have habs : |dist y o - (dist y o + dist o z) / 2| ≤ (dist y o + dist o z) / 2 := by
    rw [abs_le]; constructor <;> linarith
  have habs2 : |dist y o - (dist y o + dist o z) / 2| ^ 2 = (dist y o - dist o z) ^ 2 / 4 := by
    rw [sq_abs]; ring
  have hs0 : 0 ≤ s₀ := hs₀I.1
  have hxm0 : 0 ≤ dist x m := dist_nonneg
  have key : dist x m ^ 2 ≤ (s₀ + |dist y o - (dist y o + dist o z) / 2|) ^ 2 :=
    pow_le_pow_left₀ hxm0 hxm 2
  rw [hxy, hxz, hyz]
  nlinarith [key, habs, habs2, mul_le_mul_of_nonneg_left habs hs0]

end CapsetPaper.Geom

end

#print axioms CapsetPaper.Geom.RTree_CAT0_proof
