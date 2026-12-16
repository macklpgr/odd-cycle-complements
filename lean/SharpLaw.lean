import SitePlane

/-!
# The sharp lower bound for the small-deficit law

The conclusion quantifies over every possible reference entry. The same
pair of indices therefore witnesses the lower bound for every rotation.
-/
noncomputable section
namespace OddCycle.Stability
open OddCycle.Tomar OddCycle.Tomar.Rigid CapsetPaper.Geom
open scoped Fin.NatCast

def modulus (m : ℕ) (t : ℝ) : ℝ :=
  Real.sqrt (((m:ℝ)+1)/((m:ℝ)-1)*t)+t/((m:ℝ)-1)

variable {m : ℕ} {r t : ℝ}

theorem parametrization (hm : 2 ≤ m) (hr : 0 ≤ r) :
    modulus m (Lm m * r^2) = r/(2*ν m)+r^2/(4*μ m*ν m) := by
  have hp : (1:ℝ) < m := by exact_mod_cast hm
  have hn := ν_pos m
  have hl := Lm_pos hm
  have hm' := sub_pos.mpr hp
  unfold modulus
  congr 1
  · apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity)]
    unfold Lm ν
    field_simp
    ring
  · unfold Lm μ ν
    field_simp

theorem input_range (hm : 2 ≤ m) (ht : 0 ≤ t)
    (hb : t ≤ ((m:ℝ)-1)/(16*((m:ℝ)+1))) :
    ∃ r : ℝ, 0 ≤ r ∧ 2*r ≤ ν m ∧ t = Lm m * r^2 := by
  have hl := Lm_pos hm
  have hn := ν_pos m
  let r := Real.sqrt (t / Lm m)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hsq : r^2 = t / Lm m := Real.sq_sqrt (by positivity)
  have eq : t = Lm m * r^2 := by rw [hsq,mul_div_cancel₀ _ hl.ne']
  refine ⟨r,hr,?_,eq⟩
  apply (sq_le_sq₀ (by positivity) hn.le).mp
  apply le_of_mul_le_mul_left _ hl
  have b : Lm m * ν m ^ 2 = 4*(((m:ℝ)-1)/(16*((m:ℝ)+1))) := by
    unfold Lm ν
    field_simp
    ring
  linarith only [eq,b,hb]

theorem trial (u v r : ℝ) (h : Weights u (u+r) v) (hs : 2*u+v=1) :
    quad (side u (u+r) v) (side u v (u+r)) (side (u+r) v u) u u v = 1-r^2 := by
  have g := h.squares u u v
  rw [show u+u+v=1 by linarith only [hs]] at g
  have hv := h.hw
  apply mul_left_cancel₀ (show v^2 ≠ 0 by positivity)
  linarith only [g]

theorem short_value (hm : 2 ≤ m) (hr : 0 ≤ r) :
    side (μ m) (ν m) (μ m+r) = short m 1 - modulus m (Lm m*r^2) := by
  rw [parametrization hm hr]
  unfold short side μ ν
  field_simp
  ring

theorem nearest (hm : 2 ≤ m) (hr : 0 ≤ r) (he : 2*r ≤ ν m)
    {c : ℝ} (hc : c = 0 ∨ c = short m 1 ∨ c = long m 1) :
    modulus m (Lm m * r^2) ≤ |side (μ m) (ν m) (μ m+r) - c| := by
  have hn := ν_pos m
  have hu := hn.trans_le (ν_le_μ m)
  have b : 2*modulus m (Lm m * r^2) ≤ short m 1 := by
    rw [parametrization hm hr]
    have h0 : short m 1 = 1/(4*μ m) := by
      unfold short μ
      field_simp
    rw [h0]
    have hk : 2*μ m+r ≤ 1 := by linarith only [he,hr,μν_sum m]
    have hi := mul_le_mul_of_nonneg_left hk (show 0 ≤ 2*r by positivity)
    field_simp
    linarith only [hi,he]
  have le : short m 1 ≤ long m 1 := by
    unfold long short
    field_simp
    nlinarith only [Nat.cast_nonneg (α := ℝ) m]
  rw [short_value hm hr]
  rcases hc with rfl|rfl|rfl
  · exact le_trans (by linarith only [b]) (le_abs_self _)
  · exact le_trans (by linarith only) (neg_le_abs _)
  · exact le_trans (by linarith only [le]) (neg_le_abs _)

/-- A normalized CAT(0) list with exactly the prescribed deficit and a
single entry witnessing the lower bound against every shifted template. -/
theorem planar_lower (hm : 2 ≤ m) (ht : 0 ≤ t)
    (hb : t ≤ ((m:ℝ)-1)/(16*((m:ℝ)+1))) :
    IsCAT0 Plane ∧ ∃ x : Fin (2*m+1) → Plane, Arcs m x 0 ∧
      Cq (distances x) = 1 ∧
      edgeSum (cycleCompl (2*m+1)) (distances x) = Lm m - t ∧
      dist (x 0) (x (0-1)) = short m 1 - modulus m t ∧
      ∀ c : ℝ, c = 0 ∨ c = short m 1 ∨ c = long m 1 →
        modulus m t ≤ |dist (x 0) (x (0-1))-c| := by
  obtain ⟨r,hr,he,rfl⟩ := input_range hm ht hb
  have hn := ν_pos m
  have hu := hn.trans_le (ν_le_μ m)
  have hw : Weights (μ m) (μ m+r) (ν m) :=
    ⟨hu,by positivity,hn,by linarith only [ν_le_μ m,hu,hr],
      by linarith only [he,hn],by linarith only [hn,hr]⟩
  obtain ⟨x,hx,hc,h1,h2,h3⟩ := hw.planar hm
  refine ⟨(Balanced.Single.inner_comparison Plane).cat0,x,hx,hc,?_,
    h2.trans (short_value hm hr),?_⟩
  · rw [edgeSum_complement (by omega) (distances x) (fun _ _ => dist_comm _ _)
        (fun _ => dist_self _)]
    change OddCycle.total x - OddCycle.perimeter x = _
    rw [hx.complement (by omega) rfl,h1,h2,h3,graph_formula,trial _ _ _ hw (μν_sum m)]
    ring
  · intro c hc'
    rw [h2]
    exact nearest hm hr he hc'

#print axioms planar_lower
end OddCycle.Stability
