import DeepStrip
import SpikePolygon

/-! # The repeated right triangle for the sharp strip constant -/
open Finset
open scoped Fin.NatCast
noncomputable section
namespace OddCycle.Depth
open Balanced Balanced.Deep

section Metric
variable {E : Type*} [MetricSpace E]

theorem one_move {n : ℕ} (hn : 0 < n) (f : ℕ → E) (x y : E)
    (hx : ∀ i < n, f i=x) (hy : f n=y) :
    along n f = dist x y ∧ partialLength (n+1) n f = n*dist x y ∧
    pairs (n+1) f = n*dist x y ∧ ∀ z, radial (n+1) f z = n*dist x z + dist y z := by
  have hr (z : E) : radial n f z = n*dist x z := by
    have hs := sum_congr (rfl : range n = range n)
      (fun i hi => congrArg (fun w => dist w z) (hx i (mem_range.mp hi)))
    simpa only [radial,sum_const,card_range,nsmul_eq_mul] using hs
  have hp : pairs n f = 0 := by
    refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => ?_
    rw [hx i (mem_range.mp hi),hx j ((mem_range.mp hj).trans (mem_range.mp hi)),dist_self]
  have he (g : ℕ → ℝ) : ∑ i ∈ range n, g i * edge f i = g (n-1)*dist x y := by
    have h : ∑ i ∈ range (n-1), g i * edge f i = 0 := by
      refine sum_eq_zero fun i hi => ?_
      have hi' := mem_range.mp hi
      rw [edge,hx i (by omega),hx (i+1) (by omega),dist_self,mul_zero]
    have hs := sum_range_succ (fun i => g i*edge f i) (n-1)
    rw [Nat.sub_add_cancel hn,h,zero_add,edge,hx (n-1) (by omega),Nat.sub_add_cancel hn,hy] at hs
    exact hs
  refine ⟨by simpa only [along,one_mul] using he (fun _ => 1),?_,?_,?_⟩
  · rw [partialLength,he,weight,Nat.cast_sub hn,Nat.cast_one,Nat.cast_succ]
    ring
  · rw [pairs_extend,hp,zero_add,hy,hr]
  · intro z
    have h := sum_range_succ (fun i => dist (f i) z) n
    rw [hy,show (∑ i ∈ range n,dist (f i) z) = _ from hr z] at h
    exact h

theorem one_cross (n : ℕ) (g : ℕ → ℝ) (s : ℝ)
    (hg : ∀ i < n, g i = s) (hs : 0 < s) (hn : g n ≤ 0) :
    crossingSum (n+1) g = n*(s-g n) := by
  have h₀ : ∑ i ∈ range n, ∑ j ∈ range (n+1), cross (g i) (g j) = 0 := by
    refine sum_eq_zero fun i hi => sum_eq_zero fun j _ => ?_
    rw [hg i (mem_range.mp hi),cross,if_neg (fun he => hs.not_ge he.1)]
  have h₁ : ∑ j ∈ range n, cross (g n) (g j) = ∑ _j ∈ range n, (s-g n) := by
    refine sum_congr rfl fun j hj => ?_
    rw [hg j (mem_range.mp hj),cross,if_pos ⟨hn,hs⟩]
  rw [crossingSum,sum_range_succ,h₀,zero_add,sum_range_succ,h₁,
    cross,if_neg (fun he => hn.not_gt he.2),sum_const,card_range,nsmul_eq_mul,add_zero]

theorem one_energy {n : ℕ} (hn : 0 < n) (f : ℕ → E) (x y v : E)
    (hx : ∀ i < n, f i=x) (hy : f n=y)
    (hl : dist x v < dist x y) (hv : dist y v = 1) :
    energy (n+1) f y v = n*(2*(dist x v-1)-dist x y)+2*dist x y -
      (dist x y-dist x v+1)/((n:ℝ)+1) := by
  obtain ⟨ha,_,hp,hr⟩ := one_move hn f x y hx hy
  have hg (i : ℕ) (hi : i<n) : imbalance f y v i = dist x y-dist x v := by
    rw [imbalance,toPoint,toPoint,hx i hi]
  have hg' : imbalance f y v n = -1 := by rw [imbalance,toPoint,toPoint,hy,hv,dist_self]; ring
  have hc := one_cross n _ _ hg (sub_pos.mpr hl) (by rw [hg']; norm_num)
  rw [energy,common,Nat.add_sub_cancel,hc,hg',ha,hp,hr,hr,hy,hx 0 hn,
    dist_self,hv,beta,Nat.cast_succ]
  field_simp
  ring

end Metric

def top (K : ℝ) : Plane := !₂[K,1]
def base : Plane := !₂[0,0]
def side : Plane := !₂[0,1]
def X : Plane →ₗ[ℝ] ℝ := EuclideanSpace.projₗ 0
def Y : Plane →ₗ[ℝ] ℝ := EuclideanSpace.projₗ 1
def diag (K : ℝ) := Real.sqrt (1+K^2)
def triangle (n : ℕ) (K : ℝ) := Spike.polygon (n+1) (top K) base base side

theorem diag_gt (K : ℝ) : K < diag K := by
  by_cases hk : 0 ≤ K
  · apply (sq_lt_sq₀ hk (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by positivity)]
    linarith
  · exact lt_of_lt_of_le (lt_of_not_ge hk) (Real.sqrt_nonneg _)

theorem lengths {K : ℝ} (hk : 0 ≤ K) :
    dist (top K) base = diag K ∧ dist (top K) side = K ∧ dist base side = 1 := by
  have h (x y : Plane) : dist x y ^ 2 = (x 0-y 0)^2+(x 1-y 1)^2 := by
    rw [dist_eq_norm,EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
    simp only [Real.norm_eq_abs,sq_abs,PiLp.sub_apply]
  refine ⟨?_,?_,?_⟩
  · unfold diag
    apply (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).mp
    rw [h,Real.sq_sqrt (by positivity)]
    change (K-0)^2+(1-0)^2=1+K^2
    ring
  · apply (sq_eq_sq₀ dist_nonneg hk).mp
    rw [h]
    change (K-0)^2+(1-1)^2=K^2
    ring
  · apply (sq_eq_sq₀ dist_nonneg zero_le_one).mp
    rw [h]
    change ((0:ℝ)-0)^2+(0-1)^2=1^2
    norm_num

theorem triangle_boundary {n : ℕ} (hn : 0 < n) (K : ℝ) : BoundaryOrder (triangle n K) := by
  intro Z c
  have he : {i | c < Z (triangle n K i)} =
      {i | Spike.mask (n+1) (c < Z (top K)) (c < Z base) (c < Z base) (c < Z side) i} := by
    ext i
    simp only [Set.mem_setOf_eq,Spike.mask,triangle,Spike.polygon]
    split_ifs <;> rfl
  rw [he]
  exact Spike.four (by omega) _ _ _ _ (fun _ _ h => h) (fun _ _ h => h)

theorem triangle_data {n : ℕ} (hn : 0 < n) {K : ℝ} (hk : 0 ≤ K) :
    let p := triangle n K
    PeakData (n+1) 0 (walk p 0) (p (0+((n+1:ℕ):Fin (2*(n+1)+1)))) (p (0-1)) X Y 0 0 1 K := by
  intro p
  obtain ⟨hx,hy,hu,hv⟩ := Spike.counts n (top K) base base side
  unfold p triangle
  rw [hu,hv]
  refine ⟨?_,zero_le_one,le_rfl,le_rfl,?_,?_,?_,?_,by omega,?_⟩
  · intro z
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
    simp only [Real.norm_eq_abs,sq_abs]
    rfl
  · intro i hi
    rcases (show i ≤ n by omega).eq_or_lt with h|h
    · rw [h,hy]
      exact le_rfl
    · rw [hx i h]
      exact hk
  · change (0:ℝ) ∈ Set.Icc (0:ℝ) (0+1)
    norm_num
  · change (1:ℝ) ∈ Set.Icc (0:ℝ) (0+1)
    norm_num
  · intro i hi
    rcases (show i ≤ n by omega).eq_or_lt with h|h
    · rw [h,hy]
      change (0:ℝ) ∈ Set.Icc (0:ℝ) (0+1)
      norm_num
    · rw [hx i h]
      change (1:ℝ) ∈ Set.Icc (0:ℝ) (0+1)
      norm_num
  · rw [hx 0 hn,mul_one,sub_zero]
    exact le_rfl

theorem triangle_formula {n : ℕ} (hn : 0 < n) {K : ℝ} (hk : 0 ≤ K) :
    let p := triangle n K
    partialLength (n+1) ((n+1)-1) (walk p 0) = n*diag K ∧
    splitEnergy (n+1) p 0 =
      n*(2*(K-1)-diag K)+2*diag K - (diag K-K+1)/((n:ℝ)+1) := by
  intro p
  obtain ⟨hx,hy,hu,hv⟩ := Spike.counts n (top K) base base side
  obtain ⟨ha,hb,hc⟩ := lengths hk
  have hl : dist (top K) side < dist (top K) base := by rw [ha,hb]; exact diag_gt K
  unfold splitEnergy p triangle
  rw [hu,hv,Nat.add_sub_cancel,(one_move hn _ _ _ hx hy).2.1,
    one_energy hn _ _ _ _ hx hy hl hc,ha,hb]
  exact ⟨rfl,rfl⟩

#print axioms triangle_boundary
#print axioms triangle_data
#print axioms triangle_formula
end OddCycle.Depth
