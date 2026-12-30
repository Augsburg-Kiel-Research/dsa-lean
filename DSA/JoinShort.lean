/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinSplit
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Perm

@[expose] public section

/-!
# One-slot fillers on two sides of a central slot

Relabel requests so that their arrival order is the identity. The
departure side is read backwards, in the order σ. A filler slot is
indexed by its prefix length on the corresponding side.
-/

namespace DSA.Join.Short
open Finset

abbrev Filler (n r : ℕ) := Σ i : Fin n, Fin ((n-i.val)/r)
abbrev Job (n s : ℕ) := Together (Fin n) (Filler n 2) (Filler n s)
abbrev Old (n s : ℕ) := Apart (Fin n) (Filler n 2) (Filler n s)

variable {n s : ℕ} (σ : Equiv.Perm (Fin n))

def first : Job n s → ℕ := Sum.elim (fun i => i.val+1)
  (Sum.elim (fun r => r.1.val) (fun u => 2*n-u.1.val))

def last : Job n s → ℕ := Sum.elim (fun i => 2*n-(σ.symm i).val)
  (Sum.elim (fun r => r.1.val+1) (fun u => 2*n-u.1.val+1))

def width : Job n s → ℕ := Sum.elim (fun _ => 1)
  (Sum.elim (fun _ => 2) (fun _ => s))

def joined (hs : 0 < s) : Instance (Job n s) where
  start i := first i
  stop i := last σ i
  height i := width i
  valid := by
    intro i
    suffices first i < last σ i by exact_mod_cast this
    rcases i with c|r|u <;> simp only [first,last,Sum.elim_inl,Sum.elim_inr] <;> omega
  pos := by
    intro i
    suffices 0 < width i by exact_mod_cast this
    rcases i with c|r|u <;> simp [width,hs]

variable (hs : 0 < s)

def original := cut (joined σ hs)

theorem pairs (r : Filler n 2) : (joined σ hs).height (.inr (.inl r)) = 2 := by
  change ((2:ℕ):ℚ) = 2
  norm_num

theorem formed : Formed (original σ hs) (joined σ hs) joinTag := cut_join (pairs σ hs)

theorem active (i : Job n s) (t : ℕ) :
    (joined σ hs).Active i t ↔ first i ≤ t ∧ t < last σ i := by
  simp [Instance.Active,joined]

theorem meet (i j : Job n s) :
    (joined σ hs).Meet i j ↔ first i < last σ j ∧ first j < last σ i := by
  simp [Instance.Meet,joined]

theorem central (i : Fin n) : (joined σ hs).Active (.inl i) n := by
  rw [active]
  simp only [first,last,Sum.elim_inl]
  omega

theorem pair_slots (r : Filler n 2) :
    (joined σ hs).stop (.inr (.inl r)) = (joined σ hs).start (.inr (.inl r)) + 1 := by
  simp [joined,first,last]

def classify : Job n s → Together (Fin n) Unit Unit := Sum.map id (Sum.map (fun _ => ()) (fun _ => ()))

theorem queue : Queue.Compatible (joined σ hs) classify ∧
    Queue.Compatible (original σ hs) (classify ∘ joinTag) := by
  have hh : Queue.Compatible (joined σ hs) classify := by
    rintro (i|i|i) (j|j|j) he <;>
      simp only [classify,Sum.map_inl,Sum.map_inr,Sum.inl.injEq,Sum.inr.injEq,id_eq,reduceCtorEq] at he
    · subst j
      exact ⟨rfl,fun _ => le_rfl⟩
    · simp [joined,first,last,width]
      omega
    · simp [joined,first,last,width]
      omega
  refine ⟨hh,cut_queue hh ?_⟩
  rintro (i|i|i) j h
  · cases h
  · exact ⟨i,rfl⟩
  · cases h

theorem central_load : (joined σ hs).load n = (n:ℚ) := by
  rw [Instance.load,Instance.live,Finset.sum_filter,Fintype.sum_sum_type,Fintype.sum_sum_type]
  have hp (i : Filler n 2) : ¬ (joined σ hs).Active (.inr (.inl i)) n := by
    rw [active]; simp [first,last]
  have ht (i : Filler n s) : ¬ (joined σ hs).Active (.inr (.inr i)) n := by
    rw [active]; simp only [first,last,Sum.elim_inr]; omega
  simp only [central,hp,ht,↓reduceIte,sum_const_zero,add_zero]
  simp [joined,width]

end DSA.Join.Short
