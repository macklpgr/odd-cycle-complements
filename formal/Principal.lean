import Directions

/-! # Constructing a principal frame by rotating through a right angle -/
open Finset Real
open scoped Fin.NatCast
noncomputable section
namespace OddCycle
variable {n : ℕ} [NeZero n]

abbrev Coord := Plane →ₗ[ℝ] ℝ

def dir (p : Fin n → Plane) (X : Coord) (i : Fin n) : ℝ :=
  (X (p (i+1))-X (p i)) / length p i

def wt (p : Fin n → Plane) (i : Fin n) : ℝ := length p i / perimeter p

def cov (p : Fin n → Plane) (X Y : Coord) : ℝ :=
  avg (wt p) (fun i => dir p X i * dir p Y i)

def var (p : Fin n → Plane) (X : Coord) : ℝ :=
  avg (wt p) (fun i => dir p X i ^ 2)

theorem dir_recover (p : Fin n → Plane) (X : Coord) (i : Fin n) :
    length p i * dir p X i = X (p (i+1)) - X (p i) := by
  by_cases h : length p i = 0
  · have he := dist_eq_zero.mp h
    rw [h,zero_mul,he,sub_self]
  · exact mul_div_cancel₀ _ h

theorem wt_pos (p : Fin n → Plane) (i : Fin n) : 0 ≤ wt p i :=
  div_nonneg dist_nonneg (sum_nonneg fun _ _ => dist_nonneg)

theorem dir_mean (p : Fin n → Plane) (X : Coord) : avg (wt p) (dir p X) = 0 := by
  unfold avg wt
  simp_rw [div_mul_eq_mul_div,dir_recover,← sum_div,sum_sub_distrib]
  have he : ∑ i, X (p (i+1)) = ∑ i, X (p i) :=
    Equiv.sum_comp (Equiv.addRight (1:Fin n)) (fun i => X (p i))
  rw [he, sub_self, zero_div]

theorem cov_symm (p : Fin n → Plane) (X Y : Coord) : cov p X Y = cov p Y X := by
  unfold cov
  exact congrArg (avg (wt p)) (funext fun i => mul_comm _ _)

theorem perpendicular (p : Fin n → Plane) : ∃ X Y : Coord,
    (∀ z, ‖z‖^2 = (X z)^2+(Y z)^2) ∧ cov p X Y = 0 := by
  let P : Coord := (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 2)).toLinearMap
  let Q : Coord := (EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).toLinearMap
  let X : ℝ → Coord := fun t => cos t • P + sin t • Q
  let Y : ℝ → Coord := fun t => cos t • Q - sin t • P
  have hnorm (z : Plane) : ‖z‖^2 = (P z)^2+(Q z)^2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs,sq_abs]
    rfl
  have hframe (t : ℝ) (z : Plane) : ‖z‖^2 = (X t z)^2+(Y t z)^2 := by
    rw [hnorm]
    dsimp only [X,Y,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
    linear_combination -(P z ^ 2 + Q z ^ 2) * sin_sq_add_cos_sq t
  let f : ℝ → ℝ := fun t => cov p (X t) (Y t)
  have hcont : Continuous f := by
    dsimp only [f,cov,avg,dir,X,Y,LinearMap.add_apply,LinearMap.sub_apply,
      LinearMap.smul_apply,smul_eq_mul]
    fun_prop
  have hend : f (π/2) = -f 0 := by
    have he : f (π/2) = cov p Q (-P) := by simp [f,X,Y]
    have hz : f 0 = cov p Q P := by simp [f,X,Y,cov_symm p P Q]
    rw [he,hz]
    unfold cov avg
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [dir,LinearMap.neg_apply]
    ring
  have he : (0:ℝ) ∈ Set.range f := by
    rcases le_total (f 0) 0 with h|h
    · exact intermediate_value_univ 0 (π/2) hcont ⟨h, by linarith only [hend,h]⟩
    · exact intermediate_value_univ (π/2) 0 hcont ⟨by linarith only [hend,h],h⟩
  obtain ⟨t,ht⟩ := he
  exact ⟨X t,Y t,hframe t,ht⟩

theorem principal (p : Fin n → Plane) : ∃ X Y : Coord,
    (∀ z, ‖z‖^2 = (X z)^2+(Y z)^2) ∧ cov p X Y = 0 ∧ var p Y ≤ var p X := by
  obtain ⟨X,Y,hc,he⟩ := perpendicular p
  rcases le_total (var p Y) (var p X) with h|h
  · exact ⟨X,Y,hc,he,h⟩
  · exact ⟨Y,X,fun z => (hc z).trans (add_comm _ _), (cov_symm p Y X).trans he, h⟩

theorem frame_exists (p : Fin n → Plane) (hp : 0 < perimeter p) : Nonempty (Frame p) := by
  obtain ⟨X,Y,hc,he,hv⟩ := principal p
  have hunit (i : Fin n) : dir p X i ^ 2 + dir p Y i ^ 2 =
      if length p i = 0 then 0 else 1 := by
    split
    next h => simp [dir,h]
    next h =>
      have hd : length p i ^ 2 =
          (X (p (i+1))-X (p i))^2 + (Y (p (i+1))-Y (p i))^2 := by
        rw [length,dist_comm,dist_eq_norm,hc,map_sub,map_sub]
      unfold dir
      rw [div_pow,div_pow,← add_div,← hd,div_self (pow_ne_zero _ h)]
  have hprob : ∑ i, wt p i = 1 := by
    unfold wt
    rw [← sum_div]
    exact div_self hp.ne'
  have htrace : var p X + var p Y = 1 := by
    unfold var
    rw [← avg_add,avg,← hprob]
    refine sum_congr rfl fun i _ => ?_
    rw [hunit]
    split
    next h => simp [wt,h]
    next => simp
  have ha : Axes (wt p) (dir p X) (dir p Y) (var p Y) := by
    refine ⟨wt_pos p,hprob,?_,dir_mean p X,dir_mean p Y,?_,rfl,he,?_,?_⟩
    · intro i; rw [hunit]; split <;> norm_num
    · change var p X = _
      linarith only [htrace]
    · unfold var avg
      exact sum_nonneg fun i _ => mul_nonneg (wt_pos p i) (sq_nonneg (dir p Y i))
    · linarith only [htrace,hv]
  exact ⟨⟨X,Y,hc,wt p,dir p X,dir p Y,var p Y,ha,hp,
    fun i => mul_div_cancel₀ _ hp.ne',dir_recover p X,dir_recover p Y⟩⟩

#print axioms frame_exists
end OddCycle
