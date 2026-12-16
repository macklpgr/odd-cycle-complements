import SharpLaw

/-!
# Sharp stability on three consecutive constant blocks

The upper bound needs only a metric space, the specified blocks, and
normalization by the true maximum over probability vectors.
-/
noncomputable section
namespace OddCycle.Stability
open OddCycle.Tomar OddCycle.Tomar.Rigid
open scoped Fin.NatCast

variable {Y : Type*} [MetricSpace Y] {m n : ℕ} {r t a b c : ℝ}

theorem homogeneous (x : Fin n → Y) (hc : Cq (distances x) = 1) (i j k : Fin n) :
    feasible (dist (x i) (x j)) (dist (x i) (x k)) (dist (x j) (x k)) 0 0 := by
  intro X Y Z hx hy hz
  rcases (show 0 ≤ X+Y+Z by positivity).eq_or_lt with ha|ha
  · have hX : X = 0 := by linarith
    have hY : Y = 0 := by linarith
    have hZ : Z = 0 := by linarith
    rw [hX,hY,hZ]
    norm_num [gap]
  · have p := quad_le_Cq x i j k (X/(X+Y+Z)) (Y/(X+Y+Z)) (Z/(X+Y+Z))
      (by positivity) (by positivity) (by positivity) (by field_simp)
    rw [hc] at p
    unfold quad at p
    field_simp at p
    unfold gap
    linarith only [p]

theorem feasible.symm (hf : feasible a b c 0 0) : feasible a c b 0 0 := by
  intro X Y Z hx hy hz
  have q := hf Y X Z hy hx hz
  unfold gap at *
  linarith only [q]

theorem scaled_error (m : ℕ) (r : ℝ) :
    4*μ m*ν m*(r/(2*ν m)+r^2/(4*μ m*ν m)) = 2*μ m*r+r^2 := by
  have hn := ν_pos m
  have hu := hn.trans_le (ν_le_μ m)
  field_simp
  ring

theorem short_error (hm : 2 ≤ m) (hr : 0 ≤ r) (hν : r ≤ ν m)
    (hf : feasible a b c 0 0) (hgap : gap a b c 0 0 (μ m) (μ m) (ν m) ≤ r^2) :
    |b-short m 1| ≤ modulus m (Lm m*r^2) := by
  have hn := ν_pos m
  have hu := hn.trans_le (ν_le_μ m)
  let d := gap a b c 0 0 (μ m) (μ m) (ν m)
  have hd : 0 ≤ d := hf _ _ _ hu.le hu.le hn.le
  have hs := Real.sq_sqrt hd
  have he : Real.sqrt d ≤ r := (sq_le_sq₀ (Real.sqrt_nonneg _) hr).mp (hs.le.trans hgap)
  have H := abs_le.mp (short_transfer hf le_rfl hu hn.le (μν_sum m)
    (Real.sqrt_nonneg d) (he.trans (hν.trans (ν_le_μ m))) hs.symm)
  have eq : 4*μ m*ν m*short m 1 = ν m := by
    unfold μ ν short
    field_simp
  rw [parametrization hm hr]
  have id := scaled_error m r
  have bound := mul_le_mul_of_nonneg_left he hu.le
  have sq := hs.le.trans hgap
  apply abs_le.mpr
  constructor
  · apply le_of_mul_le_mul_left _ (show 0 < 4*μ m*ν m by positivity)
    linarith only [H.1,bound,sq,eq,id]
  · apply le_of_mul_le_mul_left _ (show 0 < 4*μ m*ν m by positivity)
    linarith only [H.2,bound,sq,eq,id,sq_nonneg (Real.sqrt d)]

theorem long_error (hm : 2 ≤ m) (hr : 0 ≤ r) (hν : r ≤ ν m)
    (hf : feasible a b c 0 0) (hgap : gap a b c 0 0 (μ m) (μ m) (ν m) ≤ r^2) :
    |a-long m 1| ≤ modulus m (Lm m*r^2) := by
  have hn := ν_pos m
  have hu := hn.trans_le (ν_le_μ m)
  let d := gap a b c 0 0 (μ m) (μ m) (ν m)
  have hd : 0 ≤ d := hf _ _ _ hu.le hu.le hn.le
  have hs := Real.sq_sqrt hd
  have he : Real.sqrt d ≤ r := (sq_le_sq₀ (Real.sqrt_nonneg _) hr).mp (hs.le.trans hgap)
  have H := abs_le.mp (long_transfer hf hu.le hn (Real.sqrt_nonneg d) (he.trans hν) hs.symm)
  have eq : 4*(μ m)^2*(1-long m 1) = (ν m)^2 := by
    unfold μ ν long
    field_simp
    ring
  rw [parametrization hm hr]
  have id := scaled_error m r
  have bound := mul_le_mul (ν_le_μ m) he (Real.sqrt_nonneg _) hu.le
  have sq := hs.le.trans hgap
  have large : 2*μ m*r+r^2 ≤ 4*(μ m)^2*(r/(2*ν m)+r^2/(4*μ m*ν m)) := by
    rw [← id]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith only [mul_le_mul_of_nonneg_left (ν_le_μ m) hu.le]
  apply abs_le.mpr
  constructor
  · apply le_of_mul_le_mul_left _ (show 0 < 4*(μ m)^2 by positivity)
    linarith only [H.1,bound,sq,eq,large]
  · apply le_of_mul_le_mul_left _ (show 0 < 4*(μ m)^2 by positivity)
    linarith only [H.2,bound,sq,eq,large,sq_nonneg (Real.sqrt d)]

theorem three_block_upper (hm : 2 ≤ m) (ht : 0 ≤ t)
    (hb : t ≤ Lm m * (ν m)^2)
    (x : Fin (2*m+1) → Y) (i : Fin (2*m+1)) (hx : Arcs m x i)
    (hc : Cq (distances x) = 1)
    (he : Lm m - t ≤ edgeSum (cycleCompl (2*m+1)) (distances x)) :
    |dist (x i) (x (i+(m:Fin (2*m+1)))) - long m 1| ≤ modulus m t ∧
    |dist (x i) (x (i-1)) - short m 1| ≤ modulus m t ∧
    |dist (x (i+(m:Fin (2*m+1)))) (x (i-1)) - short m 1| ≤ modulus m t := by
  obtain ⟨r,hr,hn,rfl⟩ : ∃ r : ℝ, 0 ≤ r ∧ r ≤ ν m ∧ t = Lm m * r^2 := by
    have hl := Lm_pos hm
    let r := Real.sqrt (t / Lm m)
    have hr : 0 ≤ r := Real.sqrt_nonneg _
    have hsq : r^2 = t / Lm m := Real.sq_sqrt (by positivity)
    have eq : t = Lm m * r^2 := by rw [hsq,mul_div_cancel₀ _ hl.ne']
    refine ⟨r,hr,?_,eq⟩
    apply (sq_le_sq₀ hr (ν_pos m).le).mp
    apply le_of_mul_le_mul_left _ hl
    rwa [← eq]
  let j := i+(m:Fin (2*m+1))
  let a := dist (x i) (x j)
  let b := dist (x i) (x (i-1))
  let c := dist (x j) (x (i-1))
  have hf : feasible a b c 0 0 := homogeneous x hc i j (i-1)
  have hq : 1-r^2 ≤ quad a b c (μ m) (μ m) (ν m) := by
    rw [edgeSum_complement (by omega) (distances x) (fun _ _ => dist_comm _ _)
      (fun _ => dist_self _)] at he
    change Lm m - Lm m*r^2 ≤ total x - perimeter x at he
    rw [hx.complement (by omega) rfl, graph_formula] at he
    apply le_of_mul_le_mul_left _ (Lm_pos hm)
    rw [mul_sub,mul_one]
    exact he
  have hsum : μ m+μ m+ν m=1 := by linarith only [μν_sum m]
  have hg : gap a b c 0 0 (μ m) (μ m) (ν m) ≤ r^2 := by
    unfold gap
    rw [hsum]
    unfold quad at hq
    linarith only [hq]
  refine ⟨long_error hm hr hn hf hg,short_error hm hr hn hf hg,
    short_error hm hr hn hf.symm ?_⟩
  unfold gap at hg ⊢
  linarith only [hg]

#print axioms three_block_upper
end OddCycle.Stability
