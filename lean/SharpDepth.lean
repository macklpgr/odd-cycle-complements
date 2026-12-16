import DeepExample

/-!
# Sharp universal depth for a prescribed split

The assertions quantify over every size m ≥ 2. Both the edge lower bound
and the finite energy have the same optimal nonnegative length coefficient.
-/
open scoped Fin.NatCast
noncomputable section
namespace OddCycle.Depth
open Balanced Balanced.Deep

def Universal (K τ : ℝ) (F : ℕ → (ℕ → Plane) → Plane → Plane → ℝ) : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ p : Fin (2*m+1) → Plane, BoundaryOrder p →
    ∀ (i : Fin (2*m+1)) (j : ℕ) (X Y : Plane →ₗ[ℝ] ℝ) (c d W : ℝ),
      PeakData m j (walk p i) (p (i+(m:Fin (2*m+1)))) (p (i-1)) X Y c d W K →
      τ * partialLength m (m-1) (walk p i) ≤
        F m (walk p i) (p (i+(m:Fin (2*m+1)))) (p (i-1))

variable {K τ : ℝ}

theorem envelope (hτ : 0 ≤ τ) (h : (τ+1)*diag K ≤ 2*(K-1)) :
    Universal K τ lowerSum := by
  intro m _ p _ i j X Y c d W hp
  let ρ := (τ+1)/2
  have hr : 1/2 ≤ ρ := by unfold ρ; linarith only [hτ]
  have hr₀ : 0 ≤ ρ := by linarith only [hr]
  have hrk : 1+ρ*diag K ≤ K := by unfold ρ; linarith only [h]
  have hd : 0 < diag K := by unfold diag; positivity
  have hr' : ρ ≤ 1 := by
    apply le_of_mul_le_mul_right _ hd
    linarith only [hrk,diag_gt K]
  let D := X (walk p i j)-c
  have hx : 0 ≤ D-K*W := sub_nonneg.mpr hp.deep
  have hs : Real.sqrt (W^2+D^2) ≤ (D-K*W)+W*diag K := by
    have hw := hp.width
    apply shifted_bound _ _ (K*W) W _ hx (mul_nonneg hw hd.le)
    · rw [sub_add_cancel,Real.sq_sqrt (by positivity),add_comm]
    · rw [mul_pow,mul_pow,diag,Real.sq_sqrt (by positivity)]
      exact le_of_eq (by ring)
  have hh : W+ρ*Real.sqrt (W^2+D^2) ≤ D := by
    linarith only [mul_le_mul_of_nonneg_left hs hr₀,mul_le_mul_of_nonneg_left hrk hp.width,
      mul_nonneg (sub_nonneg.mpr hr') hx]
  have he := strip_bound hp hr hr' hh
  rwa [show 2*ρ-1=τ by unfold ρ; ring] at he

theorem to_energy (h : Universal K τ lowerSum) : Universal K τ energy :=
  fun m hm p hp i j X Y c d W data =>
    (h m hm p hp i j X Y c d W data).trans (lowerSum_le_energy _ _ _ _)

/-- A violating triangle exists at arbitrarily large sizes. -/
theorem failure (hk : 0 ≤ K) (h : 2*(K-1) < (τ+1)*diag K) (N : ℕ) :
    ∃ m : ℕ, 2 ≤ m ∧ N ≤ m ∧ ∃ p : Fin (2*m+1) → Plane, BoundaryOrder p ∧
      PeakData m 0 (walk p 0) (p (0+(m:Fin (2*m+1)))) (p (0-1)) X Y 0 0 1 K ∧
      splitEnergy m p 0 < τ * partialLength m (m-1) (walk p 0) := by
  let D := (τ+1)*diag K-2*(K-1)
  have hd : 0 < D := sub_pos.mpr h
  obtain ⟨n,hn⟩ := exists_nat_gt (max (N:ℝ) (2*diag K/D))
  have h₁ : N < n := Nat.cast_lt.mp ((le_max_left _ _).trans_lt hn)
  have h₂ := (div_lt_iff₀ hd).mp ((le_max_right _ _).trans_lt hn)
  have hn' : 0 < n := by omega
  refine ⟨n+1,by omega,by omega,triangle n K,triangle_boundary hn' K,triangle_data hn' hk,?_⟩
  obtain ⟨hl,he⟩ := triangle_formula hn' hk
  rw [hl,he]
  have hh : 0 < (diag K-K+1)/((n:ℝ)+1) :=
    div_pos (by linarith only [diag_gt K]) (by positivity)
  unfold D at h₂
  linarith only [h₂,hh]

theorem necessary (hk : 0 ≤ K) (h : Universal K τ energy) :
    (τ+1)*diag K ≤ 2*(K-1) := by
  by_contra! hh
  obtain ⟨m,hm,_,p,hp,hd,he⟩ := failure hk hh 0
  exact he.not_ge (h m hm p hp 0 0 X Y 0 0 1 hd)

theorem sharp_depth (hk : 0 ≤ K) (hτ : 0 ≤ τ) :
    (Universal K τ lowerSum ↔ τ ≤ 2*(K-1)/Real.sqrt (1+K^2)-1) ∧
    (Universal K τ energy ↔ τ ≤ 2*(K-1)/Real.sqrt (1+K^2)-1) := by
  have hd : 0 < Real.sqrt (1+K^2) := by positivity
  rw [le_sub_iff_add_le,le_div_iff₀ hd]
  exact ⟨⟨fun h => necessary hk (to_energy h),envelope hτ⟩,
    ⟨necessary hk,fun h => to_energy (envelope hτ h)⟩⟩

theorem sign_threshold (hk : 0 ≤ K) :
    (Universal K 0 lowerSum ↔ (4+Real.sqrt 7)/3 ≤ K) ∧
    (Universal K 0 energy ↔ (4+Real.sqrt 7)/3 ≤ K) := by
  have h₀ := Real.sqrt_nonneg 7
  have h₁ := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7)
  have h₂ := Real.sq_sqrt (by positivity : (0:ℝ) ≤ 1+K^2)
  have hd : 0 < Real.sqrt (1+K^2) := by positivity
  have he : (0:ℝ) ≤ 2*(K-1)/Real.sqrt (1+K^2)-1 ↔ (4+Real.sqrt 7)/3 ≤ K := by
    rw [le_sub_iff_add_le,zero_add,le_div_iff₀ hd,one_mul]
    constructor
    · intro h
      have hs := pow_le_pow_left₀ hd.le h 2
      have hg : 1 ≤ Real.sqrt (1+K^2) := by
        apply (sq_le_sq₀ zero_le_one hd.le).mp
        linarith only [h₂,sq_nonneg K]
      have hp : 0 ≤ 3*K-4 := by linarith only [hg,h]
      have hl : Real.sqrt 7 ≤ 3*K-4 :=
        (sq_le_sq₀ h₀ hp).mp (by linarith only [h₁,h₂,hs])
      linarith only [hl]
    · intro h
      have hs := pow_le_pow_left₀ h₀ (show Real.sqrt 7 ≤ 3*K-4 by linarith only [h]) 2
      apply (sq_le_sq₀ hd.le (show 0 ≤ 2*(K-1) by linarith only [h,h₀])).mp
      linarith only [h₁,h₂,hs]
  obtain ⟨hl,hr⟩ := sharp_depth hk (le_refl 0)
  exact ⟨hl.trans he,hr.trans he⟩

#print axioms envelope
#print axioms failure
#print axioms sharp_depth
#print axioms sign_threshold
end OddCycle.Depth
