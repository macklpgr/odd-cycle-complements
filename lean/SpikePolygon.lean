import SpikeBoundary

/-! # The prescribed split at zero in the four-site counterexample -/
open Finset Set
open scoped Fin.NatCast RealInnerProductSpace
noncomputable section
namespace OddCycle.Spike
open Balanced Balanced.Single

def Valid (m : ℕ) (θ : ℝ) (p : Fin (2*m+1) → Plane) (i : Fin (2*m+1)) : Prop :=
  AllEdges m (walk p i) (p (i+(m:Fin (2*m+1)))) (p (i-1)) θ

def Universal (m : ℕ) (θ : ℝ) : Prop :=
  ∀ p : Fin (2*m+1) → Plane, BoundaryOrder p →
    ∀ i : Fin (2*m+1), Valid m θ p i → 0 ≤ splitEnergy m p i

theorem counts (n : ℕ) (x y u v : Plane) :
    let p := polygon (n+1) x y u v
    (∀ i : ℕ, i < n → walk p 0 i=x) ∧ walk p 0 n=y ∧
      p (0+((n+1:ℕ) : Fin (2*(n+1)+1)))=u ∧ p (0-1)=v := by
  intro p
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi
    unfold walk p polygon
    rw [zero_add,Fin.val_cast_of_lt (by omega),if_pos (by omega)]
  · unfold walk p polygon
    rw [zero_add,Fin.val_cast_of_lt (by omega),if_neg (by omega),if_pos (by omega)]
  · unfold p polygon
    rw [zero_add,Fin.val_cast_of_lt (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega)]
  · unfold p polygon
    have he : (1:Fin (2*(n+1)+1)) ≠ 0 := by
      intro h
      have hh := congrArg Fin.val h
      rw [Fin.val_one',Nat.mod_eq_of_lt (by omega),Fin.val_zero] at hh
      omega
    rw [zero_sub,Fin.val_neg,if_neg he,Fin.val_one',Nat.mod_eq_of_lt (by omega),
      if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem ray_edges (n : ℕ) (P Q : Plane) (a b s θ : ℝ)
    (hp : ‖P‖=1) (hq : ‖Q‖=1) (hc : 0 ≤ ⟪P,Q⟫) (hab : b ≤ a) (hs : 0 < s)
    (hθ : θ ∈ Icc (0:ℝ) Real.pi) (hcos : Real.cos θ ≤ ⟪P,Q⟫) :
    Valid (n+1) θ (polygon (n+1) (s • direction P Q a b) 0 (-P) (-Q)) 0 := by
  let x := s • direction P Q a b
  obtain ⟨hx,hy,hu,hv⟩ := counts n x 0 (-P) (-Q)
  unfold Valid
  rw [hu,hv]
  intro i hi
  have hi' : i < n := by simpa using mem_range.mp hi
  rw [hx i hi']
  rcases (show i+1 ≤ n from hi').eq_or_lt with he|he
  · rw [he,hy]
    intro t ht
    have hh : onEdge x 0 t = ((1-t)*s) • direction P Q a b := by
      unfold onEdge x
      module
    rw [hh]
    exact ray_angle _ _ _ _ _ _ hp hq hc hab
      (mul_nonneg (sub_nonneg.mpr ht.2.le) hs.le) hθ hcos
  · rw [hx (i+1) he]
    intro t _
    rw [show onEdge x x t=x by simp [onEdge]]
    exact ray_angle _ _ _ _ _ _ hp hq hc hab hs.le hθ hcos

def alpha (n : ℕ) : ℝ := A n 1 (beta (n+1))
def gamma (n : ℕ) : ℝ := B n 1 (beta (n+1))
def cost (n : ℕ) : ℝ := C n 1

def vertex (n : ℕ) (P Q : Plane) (s : ℝ) : Plane :=
  s • direction P Q (alpha n) (gamma n)

def examplePolygon (n : ℕ) (P Q : Plane) (s : ℝ) :=
  polygon (n+1) (vertex n P Q s) 0 (-P) (-Q)

theorem params (n : ℕ) (hn : 0 < n) :
    0 < alpha n ∧ 0 < gamma n ∧ 0 < cost n ∧ gamma n ≤ alpha n := by
  have ha : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have h := coefficients n 1 (beta (n+1)) ha zero_lt_one (beta_nonneg _ (by omega))
  refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
  unfold gamma alpha A B
  have he : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn)
  linarith only [he,sq_nonneg ((n:ℝ)-1)]

theorem counter (n : ℕ) (hn : 0 < n) (P Q : Plane) (s θ : ℝ)
    (hp : ‖P‖=1) (hq : ‖Q‖=1) (hc : 0 ≤ ⟪P,Q⟫) (hc' : ⟪P,Q⟫ < 1)
    (hθ : θ ∈ Icc (0:ℝ) Real.pi) (hcos : Real.cos θ ≤ ⟪P,Q⟫)
    (hs : 0 < s) (hs' : gamma n*s*‖direction P Q (alpha n) (gamma n)‖ <
      2*(‖direction P Q (alpha n) (gamma n)‖-cost n)) :
    let p := examplePolygon n P Q s
    BoundaryOrder p ∧ Valid (n+1) θ p 0 ∧ splitEnergy (n+1) p 0 < 0 := by
  intro p
  obtain ⟨ha,hb,hk,hab⟩ := params n hn
  refine ⟨boundary (by omega) _ _ _ _ _ hb hab hs,
    ray_edges _ _ _ _ _ _ _ hp hq hc hab hs hθ hcos,?_⟩
  have h₀ : dist (0:Plane) (-P) = dist 0 (-Q) := by
    rw [dist_zero_left,dist_zero_left,norm_neg,norm_neg,hp,hq]
  have h₁ := ray_order _ _ _ _ _ hp hq hc' ha hb hs
  obtain ⟨hx,hy,hu,hv⟩ := counts n (vertex n P Q s) 0 (-P) (-Q)
  have hd : 0 < ‖direction P Q (alpha n) (gamma n)‖ := by
    by_contra! hh
    have he := norm_le_zero_iff.mp hh
    rw [he,smul_zero,h₀] at h₁
    exact (lt_irrefl _) h₁
  unfold splitEnergy p examplePolygon
  rw [hu,hv,spike_energy n hn _ _ _ _ _ hx hy h₀ h₁]
  exact ray_loss P Q _ _ _ _ hp hq ha hb hs hd hs'

def first : Plane := !₂[1,0]
def second (c : ℝ) : Plane := !₂[c,Real.sqrt (1-c^2)]

theorem units (c : ℝ) (h : 0 ≤ c) (h' : c ≤ 1) :
    ‖first‖=1 ∧ ‖second c‖=1 ∧ ⟪first,second c⟫=c := by
  have hsq := Real.sq_sqrt (show 0 ≤ 1-c^2 by nlinarith only [h,h'])
  have hp : ‖first‖=1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
    simp only [Real.norm_eq_abs,sq_abs]
    change (1:ℝ)^2+0^2=1^2
    norm_num
  have hq : ‖second c‖=1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
    simp only [Real.norm_eq_abs,sq_abs]
    change c^2+Real.sqrt (1-c^2)^2=1^2
    linarith only [hsq]
  refine ⟨hp,hq,?_⟩
  have hd : ‖first-second c‖^2=(1-c)^2+(0-Real.sqrt (1-c^2))^2 := by
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
    simp only [Real.norm_eq_abs,sq_abs,PiLp.sub_apply]
    rfl
  rw [norm_sub_sq_real,hp,hq] at hd
  linarith only [hd,hsq]

#print axioms counter
#print axioms units
end OddCycle.Spike
