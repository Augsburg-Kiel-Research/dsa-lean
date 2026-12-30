/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.RoundData

@[expose] public section

/-!
# Appending the matching tests

The first slot of the suffix is the slot immediately after the final
prefix snapshot. Only the blue requests alive at that snapshot persist.
They meet every suffix request. Both parts keep their internal overlap
relations, so disjointness from the blue intervals is the entire extra
packing condition.
-/

namespace DSA.Hardness.Prefix
open Finset Spacing

variable {J I : Type} (P : Prefix J) (S : Prefix I) {t w H : ℕ}

/-- A blue request still alive in the last slot of the prefix. -/
def Blue (j : J) : Prop := P.stop j = P.T+1 ∧ P.red j = false

instance (j : J) : Decidable (P.Blue j) := by unfold Blue; infer_instance

def splice (P : Prefix J) (S : Prefix I) : Prefix (J ⊕ I) where
  T := P.T+1+S.T
  start := Sum.elim P.start (fun i => P.T+1+S.start i)
  stop := Sum.elim (fun j => if P.Blue j then P.T+1+S.T+1 else P.stop j)
    (fun i => P.T+1+S.stop i)
  height := Sum.elim P.height S.height
  red := Sum.elim P.red S.red
  valid := by
    rintro (j | i)
    · have := P.valid j
      have := P.endBy j
      simp only [Sum.elim_inl]
      split <;> omega
    · exact Nat.add_lt_add_left (S.valid i) _
  pos := by
    rintro (j | i)
    · exact P.pos j
    · exact S.pos i
  endBy := by
    rintro (j | i)
    · have := P.endBy j
      simp only [Sum.elim_inl]
      split <;> omega
    · have := S.endBy i
      simp only [Sum.elim_inr]
      omega

theorem splice_old_active (ht : t ≤ P.T) (j : J) :
    (P.splice S).Active (.inl j) t ↔ P.Active j t := by
  change (P.start j ≤ t ∧ t < if P.Blue j then P.T+1+S.T+1 else P.stop j) ↔ _
  unfold Active
  split
  · rename_i h
    have := h.1
    omega
  · rfl

theorem splice_not_new (ht : t ≤ P.T) (i : I) :
    ¬ (P.splice S).Active (.inr i) t := by
  intro h
  have early : P.T+1+S.start i ≤ t := h.1
  omega

theorem splice_blue_active (ht : t ≤ S.T) (j : J) :
    (P.splice S).Active (.inl j) (P.T+1+t) ↔ P.Blue j := by
  change (P.start j ≤ P.T+1+t ∧ P.T+1+t < if P.Blue j then P.T+1+S.T+1 else P.stop j) ↔ _
  have := P.endBy j
  have := P.valid j
  split <;> simp_all only [iff_true, iff_false] <;> omega

theorem splice_new_active (t : ℕ) (i : I) :
    (P.splice S).Active (.inr i) (P.T+1+t) ↔ S.Active i t := by
  change (P.T+1+S.start i ≤ P.T+1+t ∧ P.T+1+t < P.T+1+S.stop i) ↔ _
  unfold Active
  omega

private theorem meets (i j : J) :
    P.input.Meet i j ↔ P.start i < P.stop j ∧ P.start j < P.stop i := by
  simp [input, Instance.Meet]

private theorem left_meet (i j : J) :
    (P.splice S).input.Meet (.inl i) (.inl j) ↔ P.input.Meet i j := by
  rw [meets, meets]
  have lt (u v : J) : P.start u < (P.splice S).stop (.inl v) ↔ P.start u < P.stop v := by
    have := P.valid u
    have := P.endBy u
    change P.start u < (if P.Blue v then P.T+1+S.T+1 else P.stop v) ↔ _
    split
    · rename_i h
      have := h.1
      omega
    · rfl
  exact and_congr (lt i j) (lt j i)

private theorem right_meet (i j : I) :
    (P.splice S).input.Meet (.inr i) (.inr j) ↔ S.input.Meet i j := by
  rw [meets, meets]
  simp [splice]

private theorem cross_meet (i : I) (j : J) :
    (P.splice S).input.Meet (.inr i) (.inl j) ↔ P.Blue j := by
  rw [meets]
  have := S.valid i
  have := S.endBy i
  have := P.valid j
  have := P.endBy j
  simp only [splice, Sum.elim_inr, Sum.elim_inl]
  split <;> simp_all only [iff_true, iff_false] <;> omega

private theorem packed_iff {y : J → ℕ} :
    P.Packed y H ↔ (∀ j, y j + P.height j ≤ H) ∧
      ∀ i j, i ≠ j → P.input.Meet i j → Separate (y i) (P.height i) (y j) (P.height j) := by
  constructor
  · intro hp
    refine ⟨hp.top_nat, ?_⟩
    intro i j hne hm
    have h := hp.sep i j hne hm
    rw [P.integral i, P.integral j, Rat.cast_natCast, Rat.cast_natCast] at h
    unfold Separate
    exact_mod_cast h
  · rintro ⟨top,sep⟩
    refine ⟨Nat.cast_nonneg _, fun _ => Nat.cast_nonneg _, ?_, ?_⟩
    · intro i
      rw [P.integral i, Rat.cast_natCast]
      exact_mod_cast top i
    · intro i j hne hm
      rw [P.integral i, P.integral j, Rat.cast_natCast, Rat.cast_natCast]
      have h := sep i j hne hm
      unfold Separate at h
      exact_mod_cast h

/-- An integral placement of the concatenation is exactly a placement
of each part in which the suffix avoids the stationary blue intervals. -/
theorem splice_packed_iff [Fintype J] {y : J ⊕ I → ℕ} (hu : P.Uniform w) :
    (P.splice S).Packed y H ↔
      P.Packed (y ∘ Sum.inl) H ∧ S.Packed (y ∘ Sum.inr) H ∧
      ∀ i : I, ∀ b ∈ P.side (y ∘ Sum.inl) false, Separate (y (.inr i)) (S.height i) b w := by
  rw [packed_iff, packed_iff, packed_iff]
  constructor
  · rintro ⟨top,sep⟩
    refine ⟨⟨fun j => top (.inl j), ?_⟩, ⟨fun i => top (.inr i), ?_⟩, ?_⟩
    · intro i j ne meet
      exact sep (.inl i) (.inl j) (fun h => ne (Sum.inl.inj h)) ((P.left_meet S i j).mpr meet)
    · intro i j ne meet
      exact sep (.inr i) (.inr j) (fun h => ne (Sum.inr.inj h)) ((P.right_meet S i j).mpr meet)
    · intro i b hb
      obtain ⟨j,hj,rfl⟩ := P.mem_side.mp hb
      rw [← hu j]
      exact sep (.inr i) (.inl j.val) (by simp) ((P.cross_meet S i j.val).mpr ⟨j.property,hj⟩)
  · rintro ⟨⟨topL,sepL⟩,⟨topR,sepR⟩,clear⟩
    have cross (i : I) (j : J) (hm : (P.splice S).input.Meet (.inr i) (.inl j)) :
        Separate (y (.inr i)) (S.height i) (y (.inl j)) (P.height j) := by
      have hj := (P.cross_meet S i j).mp hm
      rw [hu ⟨j,hj.1⟩]
      exact clear i _ (P.mem_side.mpr ⟨⟨j,hj.1⟩,hj.2,rfl⟩)
    constructor
    · rintro (j | i)
      · exact topL j
      · exact topR i
    · rintro (i | i) (j | j) ne hm
      · exact sepL i j (fun h => ne (congrArg Sum.inl h)) ((P.left_meet S i j).mp hm)
      · exact (cross j i ((P.splice S).input.meet_symm hm)).symm
      · exact cross i j hm
      · exact sepR i j (fun h => ne (congrArg Sum.inr h)) ((P.right_meet S i j).mp hm)

end DSA.Hardness.Prefix
