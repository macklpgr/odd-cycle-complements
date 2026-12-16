import CNComparison

/-!
# A single comparison point on an edge

At a point with a nonnegative weighted distance difference, move the first
site inwards until the two weighted radii agree. The resulting Ptolemy
bound controls the full weighted difference from above.
-/
open Set
noncomputable section
namespace Balanced.Single
variable {E : Type*} [MetricSpace E]

def ang (z u v : E) (A B C : ℝ) : Prop :=
  (A^2+B^2-C^2)*(dist z u * dist z v) ≤
    A*B*(dist z u^2+dist z v^2-dist u v^2)

def Test (x y u v : E) (A B C : ℝ) : Prop :=
  ∃ z : E, dist x z + dist z y = dist x y ∧
    (z=x ∨ B*dist z v ≤ A*dist z u) ∧ (z=y ∨ A*dist z u ≤ B*dist z v) ∧
    ang z u v A B C

private theorem radial_square (U V D Z A B C t : ℝ) (hU : 0 < U) (hV : 0 ≤ V)
    (h : (A^2+B^2-C^2)*(U*V) ≤ A*B*(U^2+V^2-D^2))
    (ht : t*(A*U)=B*V) (hz : Z^2 ≤ (1-t)*V^2+t*D^2-t*(1-t)*U^2) :
    (A*Z)^2 ≤ (C*V)^2 := by
  have h₁ := congrArg (fun r : ℝ => A*r*(U^2+V^2-D^2)) ht
  have h₂ := congrArg (fun r : ℝ => U*r^2) ht
  dsimp only at h₁ h₂
  apply le_of_mul_le_mul_left _ hU
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h hV,
    mul_le_mul_of_nonneg_left hz (mul_nonneg hU.le (sq_nonneg A))]

theorem cone (hc : Comparison E) (z u v p : E) (A B C : ℝ)
    (ha : 0 < A) (hb : 0 < B) (hC : 0 ≤ C) (htri : A ≤ B+C)
    (hfit : B*dist z v ≤ A*dist z u) (h : ang z u v A B C) :
    A*dist p u-B*dist p v ≤ A*dist z u-B*dist z v+C*dist p z := by
  by_cases hz : z=v
  · subst z
    rw [dist_self]
    linarith only [mul_le_mul_of_nonneg_left (dist_triangle p v u) ha.le,
      mul_le_mul_of_nonneg_right htri (dist_nonneg (x := p) (y := v))]
  have hV := dist_pos.mpr hz
  have hAU := (mul_pos hb hV).trans_le hfit
  have hU : 0 < dist z u := pos_of_mul_pos_right hAU ha.le
  let t := B*dist z v/(A*dist z u)
  have ht : t ∈ Icc (0:ℝ) 1 := ⟨div_nonneg (mul_pos hb hV).le hAU.le,
    (div_le_one hAU).2 hfit⟩
  have ht' : t*(A*dist z u)=B*dist z v := div_mul_cancel₀ _ hAU.ne'
  obtain ⟨w,hw₁,hw₂,hw⟩ := hc z u t ht
  have h₀ := hw v
  rw [dist_comm v w,dist_comm v z,dist_comm v u] at h₀
  have h₁ := radial_square _ _ _ _ _ _ _ _ hU hV.le h ht' h₀
  have h₂ := le_of_sq_le_sq h₁ (mul_nonneg hC hV.le)
  have h₃ : A*dist z w = B*dist z v := by rw [hw₁]; linarith only [ht']
  have h₄ : A*dist w u = A*dist z u-B*dist z v := by rw [hw₂]; linarith only [ht']
  have hp := hc.ptolemy z w v p
  have h₅ := congrArg (fun r : ℝ => r*dist p v) h₃
  dsimp only at h₅
  have h₆ : A*dist p w ≤ B*dist p v+C*dist p z := by
    apply le_of_mul_le_mul_left _ hV
    linarith only [mul_le_mul_of_nonneg_left hp ha.le,h₅,
      mul_le_mul_of_nonneg_right h₂ (dist_nonneg (x := p) (y := z))]
  linarith only [h₄,h₆,mul_le_mul_of_nonneg_left (dist_triangle p w u) ha.le]

/-- The algebraic sign determines where the angle check is needed. -/
theorem Test.signed (hc : Comparison E) {x y u v : E} {A B C : ℝ}
    (h : Test x y u v A B C) (ha : 0 < A) (hb : 0 < B) (hC : 0 ≤ C)
    (htri : A ≤ B+C) (htri' : B ≤ A+C) :
    0 ≤ C*dist x y + A*(dist y u-dist x u) - B*(dist y v-dist x v) := by
  obtain ⟨z,he,hx,hy,hang⟩ := h
  have h₁ : A*dist x u-B*dist x v ≤ A*dist z u-B*dist z v+C*dist x z := by
    rcases hx with rfl|hx
    · simp
    · exact cone hc z u v x A B C ha hb hC htri hx hang
  have h₂ : B*dist y v-A*dist y u ≤ B*dist z v-A*dist z u+C*dist y z := by
    rcases hy with rfl|hy
    · simp
    · apply cone hc z v u y B A C hb ha hC htri' hy
      unfold ang at hang ⊢
      rw [dist_comm v u]
      linarith only [hang]
  rw [dist_comm y z] at h₂
  rw [← he]
  linarith only [h₁,h₂]

#print axioms cone
#print axioms Test.signed
end Balanced.Single
