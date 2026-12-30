/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BatchBenchmark
public import DSA.Queue

@[expose] public section

/-!
# Consecutive blocks with one possibly short final block

All allocation sizes are bounded by the queue length even if the
binary integer b is much larger.
-/
namespace DSA.Batch

structure Blocks where
  n : ℕ
  b : ℕ
  pos : 0 < b

namespace Blocks

variable (L : Blocks)

def count := (L.n+L.b-1)/L.b
abbrev Index := Fin L.count
def width (j : L.Index) := min L.b (L.n-j.val*L.b)

theorem index_iff (i : ℕ) : i < L.count ↔ i * L.b < L.n := by
  change i+1 ≤ _ / L.b ↔ _
  rw [Nat.le_div_iff_mul_le L.pos,Nat.succ_mul]
  have := L.pos
  omega

theorem size : L.count ≤ L.n := by
  by_contra! h
  have hh := (L.index_iff _).mp h
  exact (not_lt.mpr (Nat.le_mul_of_pos_right _ L.pos)) hh

theorem wp (j : L.Index) : 0 < L.width j :=
  lt_min L.pos (Nat.sub_pos_of_lt ((L.index_iff _).mp j.isLt))

theorem full (j : L.Index) (h : j.val+1 < L.count) : L.width j = L.b := by
  have hh := (L.index_iff _).mp h
  rw [Nat.succ_mul] at hh
  exact min_eq_left (by omega)

def atIndex (j : L.Index) (i : Fin (L.width j)) : Fin L.n :=
  ⟨j.val*L.b+i.val,by have := i.isLt.trans_le (min_le_right _ _); omega⟩

def first (j : L.Index) := L.atIndex j ⟨0,L.wp j⟩
def last (j : L.Index) := L.atIndex j ⟨L.width j-1,by have := L.wp j; omega⟩

theorem within (j : L.Index) (i : Fin (L.width j)) :
    L.first j ≤ L.atIndex j i ∧ L.atIndex j i ≤ L.last j := by
  simp only [first,last,Fin.le_def,atIndex]
  have := i.isLt
  omega

theorem across (j k : L.Index) (h : j < k) (i : Fin (L.width j)) (r : Fin (L.width k)) :
    L.atIndex j i < L.atIndex k r := by
  have hi := i.isLt.trans_le (min_le_left _ _)
  have he := Nat.mul_le_mul_right L.b (show j.val+1 ≤ k.val from h)
  rw [Nat.succ_mul] at he
  change j.val*L.b+i.val < k.val*L.b+r.val
  omega

def owner (i : Fin L.n) : L.Index :=
  ⟨i.val/L.b,(L.index_iff _).mpr ((Nat.div_mul_le_self _ _).trans_lt i.isLt)⟩

def offset (i : Fin L.n) : Fin (L.width (L.owner i)) :=
  ⟨i.val%L.b,lt_min (Nat.mod_lt _ L.pos) (by
    change i.val%L.b < L.n-i.val/L.b*L.b
    have := Nat.mod_add_div i.val L.b
    rw [Nat.mul_comm L.b] at this
    have := i.isLt
    omega)⟩

theorem restore (i : Fin L.n) : L.atIndex (L.owner i) (L.offset i) = i := by
  apply Fin.ext
  exact Nat.div_add_mod' _ _

theorem injective (j : L.Index) : Function.Injective (L.atIndex j) :=
  fun _ _ he => Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))

theorem unique (j k : L.Index) (i : Fin (L.width j)) (r : Fin (L.width k))
    (he : L.atIndex j i = L.atIndex k r) : j = k := by
  rcases lt_trichotomy j k with h|h|h
  · exact (ne_of_lt (L.across _ _ h i r) he).elim
  · exact h
  · exact (ne_of_lt (L.across _ _ h r i) he.symm).elim

end Blocks
end DSA.Batch
