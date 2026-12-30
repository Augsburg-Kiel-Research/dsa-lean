/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakRAMNominalMerge

@[expose] public section

namespace DSA.RAM.Peak.Nominal
open Exact Exact.Term Block Grouping
open scoped DSA.RAM.Block

/-! The merge can leave fewer than n records, but a surviving
time coordinate can still be as large as 2n−1. Counting occurrences
and accumulating strict prefixes restores dense endpoint ranks. -/

open Finset

variable {n b N i j B : ℕ} {F : Table n b N} {m s t : Mem} {I : Words}

def tally (f : Fin N → ℕ) (i a : ℕ) :=
  (univ.filter fun k : Fin N => k.val < i ∧ f k = a).card

def lower (f : Fin N → ℕ) (a : ℕ) := (univ.filter fun k => f k < a).card

theorem tally_le (f : Fin N → ℕ) (i a : ℕ) : tally f i a ≤ N :=
  (card_filter_le _ _).trans (by simp)

theorem lower_le (f : Fin N → ℕ) (a : ℕ) : lower f a ≤ N :=
  (card_filter_le _ _).trans (by simp)

theorem tally_zero (f : Fin N → ℕ) (a : ℕ) : tally f 0 a = 0 := by simp [tally]

theorem tally_next (f : Fin N → ℕ) (hi : i < N) (a : ℕ) :
    tally f (i+1) a = tally f i a + if a = f ⟨i,hi⟩ then 1 else 0 := by
  let k : Fin N := ⟨i,hi⟩
  have he (z : Fin N) : z.val < i+1 ↔ z = k ∨ z.val < i := by
    rw [← Fin.val_inj]
    change _ ↔ z.val = i ∨ _
    omega
  unfold tally
  by_cases hh : a = f k
  · have ht : (univ.filter fun z : Fin N => z.val < i+1 ∧ f z = a) =
        insert k (univ.filter fun z : Fin N => z.val < i ∧ f z = a) := by
      ext z
      simp only [mem_filter,mem_univ,true_and,he,mem_insert]
      by_cases hg : z = k <;> simp [hg,hh]
    rw [ht,card_insert_of_notMem (by simp [k]),ite_eq_left hh]
  have ht : (univ.filter fun z : Fin N => z.val < i+1 ∧ f z = a) =
      (univ.filter fun z : Fin N => z.val < i ∧ f z = a) := by
    ext z
    simp only [mem_filter,mem_univ,true_and,he]
    by_cases hg : z = k <;> simp [hg,Ne.symm hh]
  rw [ht,ite_eq_right hh,add_zero]

theorem lower_next (f : Fin N → ℕ) (a : ℕ) : lower f (a+1) = lower f a + tally f N a := by
  unfold lower tally
  rw [card_filter,card_filter,card_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  split_ifs <;> omega

def Table.rank (F : Table n b N) (a : ℕ) := lower F.left a + lower F.right a

theorem rank_zero (F : Table n b N) : F.rank 0 = 0 := by simp [Table.rank,lower]

theorem rank_next (F : Table n b N) (a : ℕ) :
    F.rank (a+1) = F.rank a + (tally F.left N a + tally F.right N a) := by
  rw [Table.rank,Table.rank,lower_next,lower_next]
  omega

theorem rank_le (v : F.Room B) (a : ℕ) : F.rank a ≤ B := by
  have := v.length
  have := v.size
  have := v.count
  have := lower_le F.left a
  have := lower_le F.right a
  unfold Table.rank
  omega

theorem rank_eq {Z : Instance (Fin N)} (hl : ∀ i, Z.start i = (F.left i:ℚ))
    (hr : ∀ i, Z.stop i = (F.right i:ℚ)) (k : Fin N ⊕ Fin N) (a : ℕ)
    (hk : Near.ends Z k = (a:ℚ)) : F.rank a = Near.rank (Near.ends Z) k := by
  rw [Near.rank,card_filter,Fintype.sum_sum_type,Table.rank,lower,lower,card_filter,card_filter]
  rw [hk]
  simp only [Near.ends,Sum.elim_inl,Sum.elim_inr,hl,hr,Nat.cast_lt]

structure Merged (F : Table n b N) (m : Mem) : Prop where
  data : Indexed F m
  row : ∀ k : Fin N, m (loc 19 k.val) = F.left k ∧
    m (loc 20 k.val) = F.right k ∧ m (loc 21 k.val) = F.height k

theorem Merged.reg (h : Merged F m) (x : ℕ) (hj : j = 65 ∨ j = 67) :
    Merged F (write m j x) := by
  refine ⟨h.data.change _ _ (.inl hj),?_⟩
  intro k
  rw [write_ne (by unfold loc;omega),write_ne (by unfold loc;omega),
    write_ne (by unfold loc;omega)]
  exact h.row k

theorem Merged.update (h : Merged F m) (j x : ℕ) : Merged F (write m (loc 22 j) x) := by
  refine ⟨h.data.change _ _ (.inr ⟨22,j,rfl,by decide,by decide⟩),?_⟩
  intro k
  rw [write_ne (by unfold loc;omega),write_ne (by unfold loc;omega),
    write_ne (by unfold loc;omega)]
  exact h.row k

end DSA.RAM.Peak.Nominal
