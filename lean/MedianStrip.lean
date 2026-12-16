import MedianBlock
import PeakData

/-! # Median cuts yield strips, including all ties -/
open Finset
open scoped Fin.NatCast
noncomputable section
namespace OddCycle
namespace Median

variable {m n : ℕ} [NeZero n]

theorem before_index (i : Fin n) : (i-1-i).val = n-1 := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have h : i-1-i = ((n-1:ℕ):Fin n) := by
    apply add_right_cancel (b := (1:Fin n))
    rw [← Nat.cast_succ,show (n-1).succ = n by omega,Fin.natCast_self]
    abel
  rw [h,Fin.val_cast_of_lt (by omega)]

theorem at_index (hn : n = 2*m+1) (p : Fin n → Plane)
    (X Y : Plane →ₗ[ℝ] ℝ) (coords : ∀ z, ‖z‖^2 = (X z)^2 + (Y z)^2)
    (c d W K : ℝ) (hw : 0 ≤ W) (hv : ∀ i, Y (p i) ∈ Set.Icc d (d+W))
    (i : Fin n) (j : ℕ) (hj : j < m) (hd : K*W ≤ X (p (i+(j:Fin n))) - c)
    (h₁ : ∀ z, c < X (p z) → (z-i).val < m)
    (h₂ : ∀ z, (z-i).val < m → c ≤ X (p z)) :
    Balanced.PeakData m j (walk p i) (p (i+(m:Fin n))) (p (i-1)) X Y c d W K := by
  refine ⟨coords,hw,?_,?_,?_,hv _,hv _,fun _ _ => hv _,hj,hd⟩
  · apply le_of_not_gt
    intro h
    have hx := h₁ _ h
    rw [add_sub_cancel_left,Fin.val_cast_of_lt (show m < n by omega)] at hx
    exact (lt_irrefl m) hx
  · apply le_of_not_gt
    intro h
    have hx := h₁ _ h
    rw [before_index] at hx
    omega
  · intro k hk
    apply h₂
    rw [add_sub_cancel_left,Fin.val_cast_of_lt (show k < n by omega)]
    exact hk

theorem central_hit {i a : Fin n} {k : ℕ} (hn : n = 2*m+1) (hm : 2 ≤ m)
    (hk : (m+1)/2 ≤ k) (hs : ∀ z, (z-a).val < k → (z-i).val < m) :
    ∃ j : ℕ, (m ≤ 2*j+2 ∧ 2*j ≤ m) ∧ ((i+(j:Fin n))-a).val < k := by
  have hd := offset_bound (show 0 < k by omega) (show m < n by omega) hs
  let d := (a-i).val
  let j := max d ((m-1)/2)
  have hj : d ≤ j ∧ j < d+k ∧ m ≤ 2*j+2 ∧ 2*j ≤ m := by
    unfold j d
    omega
  have he : i+(j:Fin n)-a = ((j-d:ℕ):Fin n) := by
    have hx : i+(j:Fin n) = a+((j-d:ℕ):Fin n) := by
      calc
        i+(j:Fin n) = i+((d+(j-d):ℕ):Fin n) := by rw [Nat.add_sub_of_le hj.1]
        _ = a+((j-d:ℕ):Fin n) := by rw [Nat.cast_add,← add_assoc]; unfold d; rw [index_recover]
    rw [hx,add_sub_cancel_left]
  refine ⟨j,hj.2.2,?_⟩
  rw [he,Fin.val_cast_of_lt (by omega)]
  omega

end Median

/-- The peak can be anywhere in the selected block. -/
theorem median_peak {m n : ℕ} [NeZero n] (hn : n = 2*m+1) (hm : 2 ≤ m)
    (p : Fin n → Plane) (hp : BoundaryOrder p) (X Y : Plane →ₗ[ℝ] ℝ)
    (coords : ∀ z, ‖z‖^2 = (X z)^2 + (Y z)^2)
    (c d W K t : ℝ) (hw : 0 ≤ W) (hv : ∀ i, Y (p i) ∈ Set.Icc d (d+W))
    (hc₁ : (univ.filter (fun i => c < X (p i))).card ≤ m)
    (hc₂ : m ≤ (univ.filter (fun i => c ≤ X (p i))).card)
    (hct : c < t) (ht : ∃ i : Fin n, t ≤ X (p i)) (hK : K*W ≤ t-c) :
    ∃ i : Fin n, ∃ j : ℕ,
      Balanced.PeakData m j (walk p i) (p (i+(m:Fin n))) (p (i-1)) X Y c d W K := by
  obtain ⟨z,hz⟩ := ht
  obtain ⟨i,h₁,h₂⟩ := Median.median_window p hp X c hc₁ hc₂ ⟨z,hct.trans_le hz⟩
  have hj := h₁ z (hct.trans_le hz)
  have hm' : 0 < m := by omega
  refine ⟨i,(z-i).val,Median.at_index hn p X Y coords c d W K hw hv i _ hj ?_ h₁ h₂⟩
  rw [Median.index_recover]
  exact hK.trans (sub_le_sub hz le_rfl)

/-- The earlier middle-vertex condition follows when a large enough upper
level set is given. For even m this permits either middle vertex. -/
theorem median_strip {m n : ℕ} [NeZero n] (hn : n = 2*m+1) (hm : 2 ≤ m)
    (p : Fin n → Plane) (hp : BoundaryOrder p) (X Y : Plane →ₗ[ℝ] ℝ)
    (coords : ∀ z, ‖z‖^2 = (X z)^2 + (Y z)^2)
    (c d W K t : ℝ) (hw : 0 ≤ W) (hv : ∀ i, Y (p i) ∈ Set.Icc d (d+W))
    (hc₁ : (univ.filter (fun i => c < X (p i))).card ≤ m)
    (hc₂ : m ≤ (univ.filter (fun i => c ≤ X (p i))).card)
    (hct : c < t) (ht : (m+1)/2 ≤ (univ.filter (fun i => t ≤ X (p i))).card)
    (hK : K*W ≤ t-c) :
    ∃ i : Fin n, ∃ j : ℕ,
      Balanced.StripData m j (walk p i) (p (i+(m:Fin n))) (p (i-1)) X Y c d W K := by
  obtain ⟨a,k,hk,ha⟩ := Median.weak_run p hp X t
  simp only [Set.mem_setOf_eq] at ha
  rw [Median.run_card _ a k hk ha] at ht
  have h₀ : t ≤ X (p a) := (ha a).mpr (by rw [sub_self,Fin.val_zero]; omega)
  obtain ⟨i,h₁,h₂⟩ := Median.median_window p hp X c hc₁ hc₂ ⟨a,hct.trans_le h₀⟩
  obtain ⟨j,hj,hz⟩ := Median.central_hit hn hm ht
    (fun z hz => h₁ z (hct.trans_le ((ha z).mpr hz)))
  have hd := hK.trans (sub_le_sub ((ha _).mpr hz) le_rfl)
  have data := Median.at_index hn p X Y coords c d W K hw hv i j (by omega) hd h₁ h₂
  exact ⟨i,j,data.coords, data.width,data.capU,data.capV,data.farX,
    data.vertU,data.vertV,data.farY,hj,data.deep⟩

#print axioms median_peak
#print axioms median_strip
end OddCycle
