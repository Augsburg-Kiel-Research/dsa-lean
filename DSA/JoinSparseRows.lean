/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinPivotCells

@[expose] public section

/-!
# Compressing an unbounded row grid

There may be exponentially many possible row indices. We examine
only the zero row and the first row above each central request,
together with at most N successor rows of each. The same argument
works with one upward shift of a suffix, as used in the parity case.
-/

namespace DSA.Join.Pivot.Sparse
open Finset
open scoped Classical

abbrev Grid := ℚ × ℚ × ℚ

def floorAt (g : Grid) (k : ℕ) : ℚ := k*g.1 + if g.2.1 ≤ k*g.1 then g.2.2 else 0

def first (g : Grid) (x : ℚ) : ℕ :=
  min ⌈x/g.1⌉₊ (max ⌈g.2.1/g.1⌉₊ ⌈(x-g.2.2)/g.1⌉₊)

variable {g : Grid} {k l : ℕ}

theorem first_iff (hb : 0 < g.1) (hd : 0 ≤ g.2.2) (x : ℚ) (k : ℕ) :
    first g x ≤ k ↔ x ≤ floorAt g k := by
  simp only [first,floorAt,min_le_iff,max_le_iff,Nat.ceil_le,div_le_iff₀ hb]
  split <;> constructor <;> intro h
  · rcases h with h | h <;> linarith
  · exact Or.inr ⟨by assumption,by linarith⟩
  · rcases h with h | h <;> linarith
  · exact Or.inl (by linarith)

theorem monotone (hb : 0 < g.1) (hd : 0 ≤ g.2.2) : Monotone (floorAt g) := by
  intro i j h
  have hh := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℚ) |>.mpr h) hb.le
  unfold floorAt
  split_ifs <;> linarith

theorem next_le (hb : 0 < g.1) (hd : 0 ≤ g.2.2) (hl : k < l) :
    floorAt g k + g.1 ≤ floorAt g l := by
  have hh := mul_le_mul_of_nonneg_right
    (Nat.cast_le (α := ℚ) |>.mpr (show k+1 ≤ l from hl)) hb.le
  push_cast at hh
  unfold floorAt
  split_ifs <;> linarith

variable {ι : Type} [Fintype ι] {X : Instance ι} {t H : ℚ} {r : Bool} {y : ι → ℚ}

theorem free_index
    (A : Palette X t H y r) (ha : A.base = floorAt g)
    {i} (hi : i ∈ side X t r) (B : Finset ℕ)
    (hB : B.card < (present X (side X t r) (sample X r i)).card) :
    ∃ k ∉ B, floorAt g k + X.height i ≤ H ∧
      ∀ j ∈ X.live t, X.Meet i j →
        floorAt g k + X.height i ≤ y j ∨ y j + X.height j ≤ floorAt g k := by
  obtain ⟨k,hk,h⟩ := exists_mem_notMem_of_card_lt_card (hB.trans_le (A.enough _ hi))
  rw [← ha]
  exact ⟨k,h,A.top _ hi _ hk,A.avoid _ hi _ hk⟩

theorem sparse_index
    (A : Palette X t H y r) (ha : A.base = floorAt g)
    (hb : 0 < g.1) (hd : 0 ≤ g.2.2)
    {i} (hi : i ∈ side X t r) (B : Finset ℕ)
    (hB : B.card < (present X (side X t r) (sample X r i)).card) :
    ∃ m p : ℕ, (m = 0 ∨ ∃ j ∈ X.live t, m = first g (y j + X.height j)) ∧
      p ≤ Fintype.card ι ∧ m+p ∉ B ∧ floorAt g (m+p) + X.height i ≤ H ∧
      ∀ j ∈ X.live t, X.Meet i j →
        floorAt g (m+p) + X.height i ≤ y j ∨ y j + X.height j ≤ floorAt g (m+p) := by
  obtain ⟨k,hk,ht,hc⟩ := free_index A ha hi B hB
  let C := (insert 0 ((X.live t).image fun j => first g (y j + X.height j))).filter
    (fun m => m ≤ k)
  have hn : C.Nonempty := ⟨0,by simp [C]⟩
  let m := C.max' hn
  obtain ⟨hm,hk'⟩ := mem_filter.mp (max'_mem C hn)
  have hw : (Icc m (min k (m+B.card)) \ B).Nonempty := by
    rcases le_total k (m+B.card) with hu|hu
    · exact ⟨k,mem_sdiff.mpr ⟨mem_Icc.mpr ⟨hk',le_min le_rfl hu⟩,hk⟩⟩
    · rw [min_eq_right hu]
      obtain ⟨p,hp,h⟩ := exists_mem_notMem_of_card_lt_card
        (show B.card < (Icc m (m+B.card)).card by rw [Nat.card_Icc]; omega)
      exact ⟨p,mem_sdiff.mpr ⟨hp,h⟩⟩
  obtain ⟨q,hq⟩ := hw
  obtain ⟨hq,hb'⟩ := mem_sdiff.mp hq
  obtain ⟨hl,hu⟩ := mem_Icc.mp hq
  have hu' := le_min_iff.mp hu
  refine ⟨m,q-m,?_,?_,?_⟩
  · rcases mem_insert.mp hm with hh|hh
    · exact Or.inl hh
    · obtain ⟨j,hj,h⟩ := mem_image.mp hh
      exact Or.inr ⟨j,hj,h.symm⟩
  · have hh := hB.trans_le (card_le_univ _)
    omega
  · rw [Nat.add_sub_of_le hl]
    have hqk := monotone hb hd hu'.1
    refine ⟨hb',by linarith,?_⟩
    intro j hj he
    rcases hc _ hj he with h|h
    · left; linarith
    · right
      rw [← first_iff hb hd]
      apply le_trans _ hl
      apply le_max'
      exact mem_filter.mpr ⟨mem_insert_of_mem (mem_image_of_mem _ hj),(first_iff hb hd _ _).mpr h⟩

end DSA.Join.Pivot.Sparse
