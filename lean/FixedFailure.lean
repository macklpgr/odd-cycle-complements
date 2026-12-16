import FixedPeak
import DeepExample

/-! # Extremizing triangles at every fixed size -/
open Finset
open scoped Fin.NatCast
noncomputable section
namespace OddCycle.Depth
open Balanced Balanced.Fixed

def Fails (m : ℕ) (K : ℝ) : Prop :=
  ∃ p : Fin (2*m+1) → Plane, BoundaryOrder p ∧
    PeakData m 0 (walk p 0) (p (0+(m:Fin (2*m+1)))) (p (0-1)) X Y 0 0 1 K ∧
    splitEnergy m p 0 < 0

theorem many_failure {m : ℕ} (hm : 3 ≤ m) {K : ℝ} (hk : 0 ≤ K) (h : K < cutoff m) :
    Fails m K := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  have hn : 0 < n := by omega
  have h₀ := not_le.mp (mt (cutoff_iff hm).mpr h.not_ge)
  rw [add_comm (K^2)] at h₀
  have h₁ : K-1 < rho (n+1) * diag K := by unfold diag; linarith only [h₀]
  have hd := denominator hm
  refine ⟨triangle n K,triangle_boundary hn K,triangle_data hn hk,?_⟩
  rw [(triangle_formula hn hk).2]
  have he : n*(2*(K-1)-diag K)+2*diag K - (diag K-K+1)/((n:ℝ)+1) =
      (2*((n+1:ℕ):ℝ)^2-2*(n+1:ℕ)+1)/((n:ℝ)+1) *
        (K-1-rho (n+1)*diag K) := by
    have hr : (2*((n+1:ℕ):ℝ)^2-2*(n+1:ℕ)+1)*rho (n+1) =
        ((n+1:ℕ):ℝ)^2-3*(n+1:ℕ)+1 := mul_div_cancel₀ _ hd.ne'
    rw [div_mul_eq_mul_div,mul_sub (2*((n+1:ℕ):ℝ)^2-2*(n+1:ℕ)+1),
      ← mul_assoc _ (rho (n+1)),hr,Nat.cast_succ]
    field_simp
    ring
  rw [he]
  exact mul_neg_of_pos_of_neg (div_pos hd (by positivity)) (sub_neg.mpr h₁)

def shifted (K : ℝ) : Plane := !₂[K,1-offset]

theorem shifted_lengths {K : ℝ} (hk : 0 ≤ K) (h : K < two) :
    dist (shifted K) side < dist (shifted K) base ∧
    dist (shifted K) base + 5*dist (shifted K) side < 5 := by
  have d (x y : Plane) : dist x y ^ 2 = (x 0-y 0)^2+(x 1-y 1)^2 := by
    rw [dist_eq_norm,EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
    simp only [Real.norm_eq_abs,sq_abs,PiLp.sub_apply]
  have h₁ : dist (shifted K) side ^ 2 = K^2+offset^2 := by
    rw [d]
    change (K-0)^2+(1-offset-1)^2 = _
    ring
  have h₂ : dist (shifted K) base ^ 2 = K^2+(1-offset)^2 := by
    rw [d]
    change (K-0)^2+(1-offset-0)^2 = _
    ring
  have h₃ := (sq_lt_sq₀ hk (hk.trans h.le)).mpr h
  have hr := r_pos
  have hu : dist (shifted K) side < 1/(1+2*r) :=
    (sq_lt_sq₀ dist_nonneg (by positivity)).mp (by linarith only [h₁,h₃,contact_distances.1])
  have hv : dist (shifted K) base < 10*r/(1+2*r) :=
    (sq_lt_sq₀ dist_nonneg (by positivity)).mp (by linarith only [h₂,h₃,contact_distances.2])
  have he : 10*r/(1+2*r)+5*(1/(1+2*r)) = 5 := by field_simp; ring
  exact ⟨(sq_lt_sq₀ dist_nonneg dist_nonneg).mp (by linarith only [h₁,h₂,offset_range.2]),
    by linarith only [hu,hv,he]⟩

theorem two_failure {K : ℝ} (hk : 0 ≤ K) (h : K < two) : Fails 2 K := by
  let p := Spike.polygon 2 (shifted K) base base side
  obtain ⟨hx,hy,hu,hv⟩ := Spike.counts 1 (shifted K) base base side
  refine ⟨p,?_,?_,?_⟩
  · intro Z c
    have he : {i | c < Z (p i)} =
        {i | Spike.mask 2 (c < Z (shifted K)) (c < Z base) (c < Z base) (c < Z side) i} := by
      ext i
      simp only [Set.mem_setOf_eq,Spike.mask,p,Spike.polygon]
      split_ifs <;> rfl
    rw [he]
    exact Spike.four (by decide) _ _ _ _ (fun _ _ h => h) (fun _ _ h => h)
  · change p (0+((2:ℕ):Fin 5)) = base at hu
    change p (0-1) = side at hv
    change ∀ i < 1, walk p 0 i = shifted K at hx
    change walk p 0 1 = base at hy
    rw [hu,hv]
    refine ⟨?_,zero_le_one,le_rfl,le_rfl,?_,?_,?_,?_,by omega,?_⟩
    · intro z
      rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
      simp only [Real.norm_eq_abs,sq_abs]
      rfl
    · intro i hi
      rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
      · rw [hx 0 (by decide)]
        exact hk
      · rw [hy]
        exact le_rfl
    · change (0:ℝ) ∈ Set.Icc (0:ℝ) (0+1)
      norm_num
    · change (1:ℝ) ∈ Set.Icc (0:ℝ) (0+1)
      norm_num
    · intro i hi
      rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
      · rw [hx 0 (by decide)]
        change 1-offset ∈ Set.Icc (0:ℝ) (0+1)
        constructor <;> linarith only [offset_range.1,offset_range.2]
      · rw [hy]
        change (0:ℝ) ∈ Set.Icc (0:ℝ) (0+1)
        norm_num
    · rw [hx 0 (by decide),mul_one,sub_zero]
      exact le_rfl
  · obtain ⟨h₁,h₂⟩ := shifted_lengths hk h
    have h₃ := (lengths hk).2.2
    have he := one_energy (n:=1) (by decide) _ _ _ _ hx hy h₁ h₃
    change energy (1+1) (walk (Spike.polygon (1+1) (shifted K) base base side) 0)
      ((Spike.polygon (1+1) (shifted K) base base side) (0+((1+1:ℕ):Fin (2*(1+1)+1))))
      ((Spike.polygon (1+1) (shifted K) base base side) (0-1)) < 0
    rw [hu,hv,he,Nat.cast_one]
    linarith only [h₂]

theorem fixed_failure {m : ℕ} (hm : 2 ≤ m) {K : ℝ} (hk : 0 ≤ K) (h : K < cutoff m) :
    Fails m K := by
  rcases hm.eq_or_lt with hm|hm
  · subst m
    rw [cutoff,if_pos rfl] at h
    exact two_failure hk h
  · exact many_failure hm hk h

#print axioms many_failure
#print axioms two_failure
#print axioms fixed_failure
end OddCycle.Depth
