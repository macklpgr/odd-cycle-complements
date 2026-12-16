import ArcAttainment

/-!
# Minimization over all cyclic shifts for three constant blocks

A template is determined by its first index. Its two long classes have
size m, and the singleton immediately precedes that index.
-/

noncomputable section
namespace OddCycle.Stability
open OddCycle.Tomar OddCycle.Tomar.Rigid CapsetPaper.Geom
open scoped Fin.NatCast

inductive Part where
  | left | right | single
open Part

def mark (m : ℕ) (k : Fin (2*m+1)) : Part :=
  if k.val < m then left else if k.val < 2*m then right else single

def entry (a b : ℝ) : Part → Part → ℝ
  | left, left | right, right | single, single => 0
  | left, right | right, left => a
  | _,_ => b

variable {Y : Type*} [MetricSpace Y] {m : ℕ} {t : ℝ}

def template (m : ℕ) (i s q : Fin (2*m+1)) : ℝ :=
  entry (long m 1) (short m 1) (mark m (s-i)) (mark m (q-i))

def Fits (m : ℕ) (x : Fin (2*m+1) → Y) (i : Fin (2*m+1)) (e : ℝ) : Prop :=
  ∀ s q, |dist (x s) (x q) - template m i s q| ≤ e

def point (m : ℕ) (x : Fin (2*m+1) → Y) (i : Fin (2*m+1)) : Part → Y
  | left => x i
  | right => x (i+(m:Fin (2*m+1)))
  | single => x (i-1)

theorem last_val (m : ℕ) : (0-1:Fin (2*m+1)).val = 2*m := by
  rw [← Transport.last_index m rfl 0,zero_add,← Nat.cast_add,Fin.val_natCast,
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem mark_single (m : ℕ) (i s : Fin (2*m+1)) :
    mark m (s-i) = single ↔ s = i-1 := by
  have p : s-i = 0-1 ↔ s = i-1 := by
    rw [sub_eq_iff_eq_add,zero_sub,add_comm (-1 : Fin (2*m+1)),sub_eq_add_neg]
  rw [← p, Fin.ext_iff,last_val]
  unfold mark
  split_ifs <;> simp <;> omega

omit [MetricSpace Y] in
theorem point_eq {x : Fin (2*m+1) → Y} {i : Fin (2*m+1)} (hx : Arcs m x i)
    (s : Fin (2*m+1)) : x s = point m x i (mark m (s-i)) := by
  have p : i+((s-i).val : Fin (2*m+1))=s := by
    have e : ((s-i).val : Fin (2*m+1))=s-i := by
      rw [Fin.ext_iff,Fin.val_natCast,Nat.mod_eq_of_lt (s-i).isLt]
    rw [e,add_sub_cancel]
  unfold mark
  split
  · rename_i h
    exact (congrArg x p).symm.trans (hx.1 _ h)
  · rename_i h₁
    split
    · rename_i h₂
      have q := hx.2 ((s-i).val-m) (by omega)
      rw [add_assoc,← Nat.cast_add,Nat.add_sub_of_le (by omega),p] at q
      exact q
    · rename_i h₂
      have eq : s = i-1 := (mark_single m i s).mp (by simp [mark,h₁,h₂])
      exact congrArg x eq

theorem fits_aligned {x : Fin (2*m+1) → Y} {i : Fin (2*m+1)} (hx : Arcs m x i) :
    Fits m x i (aligned m x i) := by
  intro s q
  rw [point_eq hx s,point_eq hx q]
  have h₀ : 0 ≤ aligned m x i :=
    le_trans (abs_nonneg _) (le_max_left _ _)
  have h₁ : |dist (x i) (x (i+(m:Fin (2*m+1)))) - long m 1| ≤ aligned m x i :=
    le_max_left _ _
  have h₂ : |dist (x i) (x (i-1)) - short m 1| ≤ aligned m x i :=
    le_max_of_le_right (le_max_left _ _)
  have h₃ : |dist (x (i+(m:Fin (2*m+1)))) (x (i-1)) - short m 1| ≤ aligned m x i :=
    le_max_of_le_right (le_max_right _ _)
  unfold template
  cases mark m (s-i) <;> cases mark m (q-i) <;> simp only [point,entry,dist_self,
    sub_self,abs_zero] <;> first | assumption | rw [dist_comm]; assumption

/-- A pair m labels apart straddles the two reference blocks as long as
neither label is the reference singleton. -/
theorem across (m : ℕ) (k : Fin (2*m+1)) (h : k.val ≠ 2*m)
    (h' : (k+(m:Fin (2*m+1))).val ≠ 2*m) :
    entry (long m 1) (short m 1) (mark m k) (mark m (k+(m:Fin (2*m+1)))) =
      long m 1 := by
  unfold mark
  rw [Fin.val_add,Fin.val_natCast,Nat.mod_eq_of_lt (show m < 2*m+1 by omega)] at h' ⊢
  by_cases h₁ : k.val + m < 2*m+1
  · rw [Nat.mod_eq_of_lt h₁] at h' ⊢
    rw [if_pos (by omega : k.val < m),if_neg (by omega : ¬ k.val + m < m),
      if_pos (by omega : k.val + m < 2*m)]
    rfl
  · rw [Nat.mod_eq_sub_mod (by omega : 2*m+1 ≤ k.val+m),
      Nat.mod_eq_of_lt (by omega : k.val+m-(2*m+1) < 2*m+1)] at h' ⊢
    rw [if_neg (by omega : ¬ k.val < m),if_pos (by omega : k.val < 2*m),
      if_pos (by omega : k.val+m-(2*m+1) < m)]
    rfl


variable {x : Fin (2*m+1) → Y} {i j : Fin (2*m+1)} {e : ℝ}

theorem long_pair (hm : 2 ≤ m) (hx : Arcs m x i) (hf : Fits m x j e) :
    |dist (x i) (x (i+(m:Fin (2*m+1)))) - long m 1| ≤ e := by
  obtain ⟨r,hr,p,q⟩ : ∃ r : ℕ, r < m ∧ ((j-1)-i).val ≠ r ∧ ((j-1)-i).val ≠ r+m := by
    by_cases h : ((j-1)-i).val = 0 ∨ ((j-1)-i).val = m
    · exact ⟨1,by omega,by omega,by omega⟩
    · exact ⟨0,by omega,by omega,by omega⟩
  have avoid (k : ℕ) (hk : k < 2*m+1) (hp : ((j-1)-i).val ≠ k) :
      (i+(k:Fin (2*m+1))-j).val ≠ 2*m := by
    intro hu
    have hj : i+(k:Fin (2*m+1)) = j-1 :=
      (mark_single m _ _).mp (by simp only [mark,hu]; split_ifs <;> first | rfl | omega)
    rw [← hj,add_sub_cancel_left,Fin.val_natCast,Nat.mod_eq_of_lt hk] at hp
    exact hp rfl
  have hp := avoid r (by omega) p
  have hq := avoid (r+m) (by omega) q
  rw [Nat.cast_add,← add_assoc,← sub_add_eq_add_sub] at hq
  have h := hf (i+(r:Fin (2*m+1))) (i+(r:Fin (2*m+1))+(m:Fin (2*m+1)))
  unfold template at h
  have hu : i+(r:Fin (2*m+1))+(m:Fin (2*m+1))-j =
      i+(r:Fin (2*m+1))-j+(m:Fin (2*m+1)) := sub_add_eq_add_sub _ _ _ |>.symm
  rw [hu,across m _ hp hq,hx.1 r hr,
      add_right_comm i (r:Fin (2*m+1)) (m:Fin (2*m+1)),hx.2 r hr] at h
  exact h

omit [MetricSpace Y] in
theorem mate (hm : 2 ≤ m) (hx : Arcs m x i) (s : Fin (2*m+1)) (hs : s ≠ i-1) :
    ∃ q, q ≠ s ∧ x s = x q := by
  let k := (s-i).val
  have prev : mark m (s-i) ≠ single := mt (mark_single m i s).mp hs
  have bound : k < 2*m := by
    by_contra! h
    apply prev
    unfold mark
    dsimp only [k] at h
    rw [if_neg (by omega),if_neg (by omega)]
  obtain ⟨r,hr,hk,he⟩ : ∃ r : ℕ, r < 2*m ∧ r ≠ k ∧ (r < m ↔ k < m) := by
    by_cases h : k < m
    · by_cases h₀ : k = 0
      · exact ⟨1,by omega,by omega,by omega⟩
      · exact ⟨0,by omega,by omega,by omega⟩
    · by_cases h₀ : k = m
      · exact ⟨m+1,by omega,by omega,by omega⟩
      · exact ⟨m,by omega,by omega,by omega⟩
  let q := i+(r:Fin (2*m+1))
  have hv : (q-i).val=r := by
    dsimp only [q]
    rw [add_sub_cancel_left,Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
  refine ⟨q,fun h => hk (hv.symm.trans (congrArg (fun v => (v-i).val) h)),?_⟩
  have eq : mark m (q-i) = mark m (s-i) := by
    unfold mark
    rw [hv]
    dsimp only [k] at he bound
    split_ifs <;> first | rfl | omega
  rw [point_eq hx s,point_eq hx q,eq]

theorem wrong_shift (hm : 2 ≤ m) (hx : Arcs m x i) (hf : Fits m x j e) (h : j ≠ i) :
    short m 1 ≤ e := by
  obtain ⟨q,hq,he⟩ := mate hm hx (j-1) (by simpa only [ne_eq,sub_left_inj] using h)
  have p := hf (j-1) q
  have hg : entry (long m 1) (short m 1) single (mark m (q-j)) = short m 1 := by
    have hu := mt (mark_single m j q).mp hq
    cases eq : mark m (q-j) <;> first | rfl | exact False.elim (hu eq)
  unfold template at p
  rw [(mark_single m j _).mpr rfl,hg,he,dist_self,zero_sub,abs_neg] at p
  exact (le_abs_self _).trans p

theorem aligned_minimal (hm : 2 ≤ m) (hx : Arcs m x i) (hc : Cq (distances x) = 1)
    (hf : Fits m x j e) : aligned m x i ≤ e := by
  refine max_le (long_pair hm hx hf) ?_
  by_cases h : j = i
  · subst j
    have a := hf i (i-1)
    have b := hf (i+(m:Fin (2*m+1))) (i-1)
    have p : mark m (i-i) = left := by simp [mark,show 0 < m by omega]
    have q : mark m (i+(m:Fin (2*m+1))-i) = right := by
      unfold mark
      rw [add_sub_cancel_left,Fin.val_natCast,Nat.mod_eq_of_lt (by omega),
        if_neg (by omega),if_pos (by omega)]
    unfold template at a b
    rw [p,(mark_single m i _).mpr rfl] at a
    rw [q,(mark_single m i _).mpr rfl] at b
    exact max_le a b
  · have p := wrong_shift hm hx hf h
    have d := (homogeneous x hc i (i+(m:Fin (2*m+1))) (i-1)).distance
    exact (max_le (short_bound m dist_nonneg d.2.1) (short_bound m dist_nonneg d.2.2)).trans p

#print axioms aligned_minimal
end OddCycle.Stability
