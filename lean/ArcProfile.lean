import ThreeBlocks

/-!
# The exact profile for fixed constant blocks, upper bound

The displayed formula is written piecewise, with the long-distance
branch parametrized by the clamped square root of 1 minus that distance.
-/

noncomputable section
namespace OddCycle.Stability
open OddCycle.Tomar OddCycle.Tomar.Rigid
open scoped Fin.NatCast

def base (m : ℕ) : ℝ := 1/(2*((m:ℝ)+1))
def step (m : ℕ) (t : ℝ) : ℝ := Real.sqrt (t / ((m:ℝ)^2-1))
def radius (m : ℕ) (t : ℝ) : ℝ := min 1 (base m + step m t)
def changeover (m : ℕ) : ℝ := Lm m * (ν m)^2

def envelope (m : ℕ) (t : ℝ) : ℝ :=
  if t < changeover m then modulus m t
  else max (short m 1) (radius m t ^ 2 - base m ^ 2)

def err (m : ℕ) (a b c : ℝ) : ℝ :=
  max |a-long m 1| (max |b-short m 1| |c-short m 1|)

def value (m : ℕ) (a b c : ℝ) : ℝ :=
  ((m:ℝ)^2-1)*a + ((m:ℝ)-1)*(b+c)

variable {m : ℕ} {t a b c u : ℝ}

theorem changeover_eq (m : ℕ) : changeover m = ((m:ℝ)-1)/(4*((m:ℝ)+1)) := by
  unfold changeover ν Lm
  field_simp

theorem long_eq (m : ℕ) : long m 1 = 1-base m^2 := by
  unfold long base
  field_simp
  ring

theorem base_bounds (m : ℕ) : 0 < base m ∧ base m ≤ 1 := by
  unfold base
  exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr
    (by linarith only [Nat.cast_nonneg (α := ℝ) m])⟩

theorem square_pos (hm : 2 ≤ m) : 0 < (m:ℝ)^2-1 := by
  have h : (1:ℝ) < m := by exact_mod_cast hm
  nlinarith only [h]

theorem value_identity (m : ℕ) (u : ℝ) :
    Lm m - value m (1-u^2) ((1+u)/2) ((1+u)/2) =
      ((m:ℝ)^2-1)*(u-base m)^2 := by
  unfold Lm value base
  field_simp
  ring

theorem feasible.distance (hf : feasible a b c 0 0) : a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 := by
  have f := hf 1 1 0 (by norm_num) (by norm_num) le_rfl
  have g := hf 1 0 1 (by norm_num) le_rfl (by norm_num)
  have k := hf 0 1 1 le_rfl (by norm_num) (by norm_num)
  unfold gap at f g k
  exact ⟨by linarith only [f],by linarith only [g],by linarith only [k]⟩

theorem feasible.curve (hf : feasible (1-u^2) b c 0 0) (hu : 0 ≤ u) :
    b+c ≤ 1+u := by
  have test (s : ℝ) (hs : 0 ≤ s) : 0 ≤ u^2 + 2*s*(1-b-c) + s^2 := by
    have p := hf 1 1 (2*s) (by norm_num) (by norm_num) (by positivity)
    unfold gap at p
    linarith only [p]
  rcases hu.eq_or_lt with he|hp
  · subst u
    by_contra! h
    have f := test (b+c-1) (by linarith)
    nlinarith only [f, sq_pos_of_pos (show 0 < b+c-1 by linarith)]
  · apply le_of_mul_le_mul_left _ hp
    linarith only [test u hu]

theorem interval (hm : 2 ≤ m) (ht : 0 ≤ t) :
    base m ≤ radius m t ∧ radius m t ≤ 1 ∧
    ((m:ℝ)^2-1)*(radius m t-base m)^2 ≤ t := by
  have hs := square_pos hm
  have h0 : 0 ≤ step m t := Real.sqrt_nonneg _
  have h1 : base m ≤ radius m t := le_min (base_bounds m).2 (le_add_of_nonneg_right h0)
  have h2 : radius m t ≤ base m + step m t := min_le_right _ _
  refine ⟨h1,min_le_left _ _,?_⟩
  have hl : (radius m t-base m)^2 ≤ step m t ^ 2 :=
    (sq_le_sq₀ (sub_nonneg.mpr h1) h0).mpr (by linarith only [h2])
  rw [step,Real.sq_sqrt (by positivity)] at hl
  rw [mul_comm]
  exact (le_div_iff₀ hs).mp hl

theorem long_bound (hm : 2 ≤ m) (ht : 0 ≤ t) (ha : 0 ≤ a)
    (hf : feasible a b c 0 0) (he : Lm m - t ≤ value m a b c) :
    |a-long m 1| ≤ radius m t^2-base m^2 := by
  have h1 := hf.distance.1
  let u := Real.sqrt (1-a)
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hd : a=1-u^2 := by rw [show u^2 = 1-a from Real.sq_sqrt (by linarith)]; ring
  rw [hd] at hf he ⊢
  have hbc := hf.curve hu
  have hm' : (1:ℝ) < m := by exact_mod_cast hm
  have hi : ((m:ℝ)^2-1)*(u-base m)^2 ≤ t := by
    rw [← value_identity]
    unfold value at he ⊢
    linarith only [he,mul_le_mul_of_nonneg_left hbc (sub_nonneg.mpr hm'.le)]
  have hs := square_pos hm
  have hz : |u-base m| ≤ step m t := by
    apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [sq_abs,Real.sq_sqrt (by positivity)]
    exact (le_div_iff₀ hs).mpr (by rwa [mul_comm])
  have hb := (base_bounds m).1
  have hu1 : u ≤ 1 := by nlinarith only [ha,hd,hu]
  have hf2 : 2*base m ≤ 1 := by
    unfold base
    field_simp
    linarith only [Nat.cast_nonneg (α := ℝ) m]
  have huR : u ≤ radius m t :=
    le_min hu1 (by linarith only [(abs_le.mp hz).2])
  have hR : 2*base m-u ≤ radius m t :=
    le_min (by linarith only [hu,hf2]) (by linarith only [(abs_le.mp hz).1])
  have two : 2*base m ≤ radius m t + u := by linarith only [hR]
  rw [long_eq]
  apply abs_le.mpr
  constructor
  · nlinarith only [huR,hu]
  · nlinarith only [sq_nonneg (radius m t-u),
      sq_le_sq₀ (show 0 ≤ 2*base m by positivity)
       (show 0 ≤ radius m t+u by linarith only [huR,hu]) |>.mpr two]

theorem short_bound (m : ℕ) (hb : 0 ≤ b) (hb' : b ≤ 1) : |b-short m 1| ≤ short m 1 := by
  have h : 1 ≤ 2*short m 1 := by
    unfold short
    field_simp
    linarith only
  exact abs_le.mpr ⟨by linarith only [hb],by linarith only [hb',h]⟩

theorem small_param (hm : 2 ≤ m) (ht : 0 ≤ t) (hb : t < changeover m) :
    ∃ r : ℝ, 0 ≤ r ∧ r < ν m ∧ t = Lm m * r^2 := by
  have hl := Lm_pos hm
  let r := Real.sqrt (t / Lm m)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hsq : r^2 = t / Lm m := Real.sq_sqrt (by positivity)
  have eq : t = Lm m * r^2 := by rw [hsq,mul_div_cancel₀ _ hl.ne']
  refine ⟨r,hr,?_,eq⟩
  apply (sq_lt_sq₀ hr (ν_pos m).le).mp
  apply lt_of_mul_lt_mul_left _ hl.le
  rwa [← eq]


variable {Y : Type*} [MetricSpace Y]

def aligned (m : ℕ) (x : Fin (2*m+1) → Y) (i : Fin (2*m+1)) : ℝ :=
  err m (dist (x i) (x (i+(m:Fin (2*m+1))))) (dist (x i) (x (i-1)))
    (dist (x (i+(m:Fin (2*m+1)))) (x (i-1)))

theorem block_value (hm : 2 ≤ m)
    (x : Fin (2*m+1) → Y) (i : Fin (2*m+1)) (hx : Arcs m x i) :
    edgeSum (cycleCompl (2*m+1)) (distances x) =
      value m (dist (x i) (x (i+(m:Fin (2*m+1))))) (dist (x i) (x (i-1)))
        (dist (x (i+(m:Fin (2*m+1)))) (x (i-1))) := by
  rw [edgeSum_complement (by omega) (distances x) (fun _ _ => dist_comm _ _)
    (fun _ => dist_self _)]
  exact hx.complement (by omega) rfl

/-- All deficits and arbitrary metric spaces, with the three arcs fixed. -/
theorem profile_upper (hm : 2 ≤ m) (ht : 0 ≤ t)
    (x : Fin (2*m+1) → Y) (i : Fin (2*m+1)) (hx : Arcs m x i)
    (hc : Cq (distances x) = 1)
    (he : Lm m - t ≤ edgeSum (cycleCompl (2*m+1)) (distances x)) :
    aligned m x i ≤ envelope m t := by
  unfold aligned err envelope
  split
  · rename_i hb
    obtain ⟨ha,hb,hc⟩ := three_block_upper hm ht hb.le x i hx hc he
    exact max_le ha (max_le hb hc)
  · have hf := homogeneous x hc i (i+(m:Fin (2*m+1))) (i-1)
    rw [block_value hm x i hx] at he
    apply max_le
    · exact le_max_of_le_right (long_bound hm ht dist_nonneg hf he)
    · exact le_max_of_le_left (max_le (short_bound m dist_nonneg hf.distance.2.1)
        (short_bound m dist_nonneg hf.distance.2.2))

#print axioms profile_upper
end OddCycle.Stability
