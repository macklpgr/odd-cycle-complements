import TurnOrder
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# From the monotone-turn polygon predicate to half-plane boundary order

The predicate is the one in Tejasvi Singh Tomar's ancillary library,
PartII/Defs.lean at revision 9f03cecf86ec89d913babc70d65d04c19db5d66b.
The two real coordinates are embedded into the Euclidean plane, so the
product sup metric never enters.
-/
open scoped Fin.NatCast
noncomputable section
namespace OddCycle.Tomar

def eucl (p q : ℝ × ℝ) : ℝ := Real.sqrt ((p.1 - q.1)^2 + (p.2 - q.2)^2)

def IsConvexPolygon {N : ℕ} (p : Fin (N+1) → ℝ × ℝ) : Prop :=
  ∃ θ : Fin (N+1) → ℝ,
    ((Monotone θ ∧ θ (Fin.last N) ≤ θ 0 + 2 * Real.pi) ∨
      (Antitone θ ∧ θ 0 ≤ θ (Fin.last N) + 2 * Real.pi)) ∧
    ∀ i, ∃ ℓ : ℝ, 0 ≤ ℓ ∧
      p (finRotate (N+1) i) - p i = (ℓ * Real.cos (θ i), ℓ * Real.sin (θ i))

def point (p : ℝ × ℝ) : Plane := !₂[p.1,p.2]

theorem point_dist (p q : ℝ × ℝ) : dist (point p) (point q) = eucl p q := by
  have he : dist (point p) (point q)^2 = (p.1-q.1)^2+(p.2-q.2)^2 := by
    rw [dist_eq_norm,EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
    simp only [Real.norm_eq_abs,sq_abs,PiLp.sub_apply]
    rfl
  rw [eucl,← he,Real.sqrt_sq dist_nonneg]

theorem point_linear (X : Plane →ₗ[ℝ] ℝ) (p : ℝ × ℝ) :
    X (point p) = p.1 * X (point (1,0)) + p.2 * X (point (0,1)) := by
  have he : point p = p.1 • point (1,0) + p.2 • point (0,1) := by
    ext i
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · change p.1 = p.1*(1:ℝ) + p.2*0
      ring
    · change p.2 = p.1*(0:ℝ) + p.2*1
      ring
  rw [he,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]

variable {N : ℕ} {p : Fin (N+1) → ℝ × ℝ}

theorem boundary (hp : IsConvexPolygon p) : BoundaryOrder (fun i => point (p i)) := by
  intro X c
  obtain ⟨θ,ht,he⟩ := hp
  let A := X (point (1,0))
  let B := X (point (0,1))
  let v := fun i => X (point (p i))
  have hf : ∀ i, ∃ w : ℝ, 0 ≤ w ∧ v (i+1)-v i=w*Tour.proj A B (θ i) := by
    intro i
    obtain ⟨w,hw,h⟩ := he i
    rw [finRotate_succ_apply] at h
    have hx : (p (i+1)).1 - (p i).1 = w*Real.cos (θ i) := congrArg Prod.fst h
    have hy : (p (i+1)).2 - (p i).2 = w*Real.sin (θ i) := congrArg Prod.snd h
    refine ⟨w,hw,?_⟩
    dsimp only [v]
    rw [point_linear X (p (i+1)),point_linear X (p i)]
    unfold Tour.proj A B
    rw [eq_add_of_sub_eq hx,eq_add_of_sub_eq hy]
    ring
  rcases ht with h|h
  · apply Tour.run_of_turn v θ A B c h.1 _ hf
    intro i j
    have hi := h.1 (Fin.le_last i)
    have hj := h.1 (Fin.zero_le j)
    linarith only [hi,hj,h.2]
  · apply Tour.run_of_turn v (fun i => -θ i) A (-B) c
    · intro i j hij
      exact neg_le_neg (h.1 hij)
    · intro i j
      have hi := h.1 (Fin.le_last i)
      have hj := h.1 (Fin.zero_le j)
      linarith only [hi,hj,h.2]
    · intro i
      obtain ⟨w,hw,hh⟩ := hf i
      exact ⟨w,hw,by simpa only [Tour.proj,Real.cos_neg,Real.sin_neg,neg_mul_neg] using hh⟩

#print axioms point_dist
#print axioms boundary
end OddCycle.Tomar
