/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinSplit

@[expose] public section

/-!
# Persistent pairs and triples

Use zero-based indices for the rows and columns. Row i of central
cells arrives at slot i+1. Column j departs at slot a+j+1.
-/

namespace DSA.Join.Grid
open Finset

abbrev Cell (a b : ℕ) := Fin a × Fin b
abbrev Pair (a b : ℕ) := Fin a × Fin (b/2)
abbrev Triple (a b : ℕ) := Fin (a/3) × Fin b
abbrev Job (a b : ℕ) := Together (Cell a b) (Pair a b) (Triple a b)
abbrev Old (a b : ℕ) := Apart (Cell a b) (Pair a b) (Triple a b)

variable {a b : ℕ}

def first : Job a b → ℕ := Sum.elim (fun c => c.1.val+1)
  (Sum.elim (fun _ => 0) (fun u => a+u.2.val+1))

def last : Job a b → ℕ := Sum.elim (fun c => a+c.2.val+1)
  (Sum.elim (fun r => r.1.val+1) (fun _ => a+b+1))

def width : Job a b → ℕ := Sum.elim (fun _ => 1) (Sum.elim (fun _ => 2) (fun _ => 3))

def joined (a b : ℕ) : Instance (Job a b) where
  start i := first i
  stop i := last i
  height i := width i
  valid := by
    intro i
    suffices first i < last i by exact_mod_cast this
    rcases i with c|r|u <;> simp only [first,last,Sum.elim_inl,Sum.elim_inr] <;> omega
  pos := by
    intro i
    suffices 0 < width i by exact_mod_cast this
    rcases i with c|r|u <;> simp [width]

def original (a b : ℕ) : Instance (Old a b) := cut (joined a b)

theorem pairs (r : Pair a b) : (joined a b).height (.inr (.inl r)) = 2 := by
  change ((2:ℕ):ℚ) = 2
  norm_num

theorem formed (a b : ℕ) : Formed (original a b) (joined a b) joinTag := cut_join pairs

theorem active (i : Job a b) (t : ℕ) :
    (joined a b).Active i t ↔ first i ≤ t ∧ t < last i := by
  simp [Instance.Active,joined]

theorem meet (i j : Job a b) :
    (joined a b).Meet i j ↔ first i < last j ∧ first j < last i := by
  simp [Instance.Meet,joined]

abbrev Classes (n : ℕ) := Fin n ⊕ Unit ⊕ Unit

def classify {n : ℕ} (f : Cell a b → Fin n) : Job a b → Classes n :=
  Sum.map f (Sum.map (fun _ => ()) (fun _ => ()))

theorem compatible {n : ℕ} {f : Cell a b → Fin n}
    (hf : ∀ i j, f i = f j → i.1 = j.1 ∨ i.2 = j.2) :
    Queue.Compatible (joined a b) (classify f) := by
  rintro (i|i|i) (j|j|j) he <;>
    simp only [classify,Sum.map_inl,Sum.map_inr,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq] at he
  · rcases hf _ _ he with h|h
    · simp [joined,first,last,width,h]
    · simp [joined,first,last,width,h]
  · simp [joined,first,last,width]
  · simp [joined,first,last,width]

theorem queue_count (a b : ℕ) :
    ∃ f : Cell a b → Fin (min a b),
      Queue.Compatible (joined a b) (classify f) ∧
      Queue.Compatible (original a b) (classify f ∘ joinTag) := by
  suffices ∃ f : Cell a b → Fin (min a b), Queue.Compatible (joined a b) (classify f) by
    obtain ⟨f,hf⟩ := this
    refine ⟨f,hf,cut_queue hf ?_⟩
    rintro (i|i|i) j h
    · cases h
    · exact ⟨i,rfl⟩
    · cases h
  rcases le_total a b with h|h
  · rw [min_eq_left h]
    exact ⟨Prod.fst,compatible (fun _ _ h => Or.inl h)⟩
  · rw [min_eq_right h]
    exact ⟨Prod.snd,compatible (fun _ _ h => Or.inr h)⟩

theorem central_load (a b : ℕ) : (joined a b).load a = (↑(a*b:ℕ) : ℚ) := by
  rw [Instance.load,Instance.live,Finset.sum_filter,Fintype.sum_sum_type,Fintype.sum_sum_type]
  have hc (i : Cell a b) : (joined a b).Active (.inl i) a := by
    rw [active]; simp [first,last]
  have hp (i : Pair a b) : ¬ (joined a b).Active (.inr (.inl i)) a := by
    rw [active]; simp [first,last]
  have ht (i : Triple a b) : ¬ (joined a b).Active (.inr (.inr i)) a := by
    rw [active]; simp [first,last]
  simp only [hc,hp,ht,↓reduceIte,sum_const_zero,add_zero]
  simp [joined,width,Fintype.card_prod]

end DSA.Join.Grid
