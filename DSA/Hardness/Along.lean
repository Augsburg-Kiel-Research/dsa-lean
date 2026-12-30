/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import DSA.Hardness.Actions

@[expose] public section

/-!
# Consecutive instructions

At index n, n changes have already occurred. Splitting a sequence
shifts the starting index by exactly the length of its first part.
-/

namespace DSA.Hardness.Tests

variable {α : Type} {P Q : ℕ → α → Prop} {n : ℕ} {u v : List α}

def Along (P : ℕ → α → Prop) (n : ℕ) (u : List α) : Prop :=
  ∀ i a, u[i]? = some a → P (n+i) a

@[simp] theorem along_nil : Along P n [] := by simp [Along]

theorem along_cons {a : α} : Along P n (a::u) ↔ P n a ∧ Along P (n+1) u := by
  constructor
  · intro h
    exact ⟨h 0 a rfl, fun i b hb => by
      rw [Nat.add_assoc,Nat.add_comm 1 i]
      exact h (i+1) b (by simpa using hb)⟩
  · rintro ⟨ha,h⟩ (i|i) b hb
    · simp at hb
      exact hb ▸ ha
    · rw [show n+(i+1) = n+1+i by omega]
      exact h i b (by simpa using hb)

theorem along_append :
    Along P n (u ++ v) ↔ Along P n u ∧ Along P (n+u.length) v := by
  induction u generalizing n with
  | nil => simp
  | cons a u ih =>
    rw [List.cons_append,along_cons,ih,along_cons,List.length_cons,
      show n + (u.length+1) = n+1+u.length by omega, and_assoc]

theorem Along.map (h : Along P n u) (f : ∀ i a, P i a → Q i a) :
    Along Q n u := fun i a hi => f _ _ (h i a hi)

structure History (m : ℕ) (Room : Type) where
  x : ℕ → Fin 4 → Room → Fin m
  ht : ℕ → Fin 4 → Fin m → ℕ

namespace History

variable {m : ℕ} {Room : Type} (h : History m Room)

def Normal (U n : ℕ) := h.ht n = fun _ _ => U

structure Step (q U n : ℕ) (s : Act m) : Prop where
  ht : ∀ a x, h.ht (n+1) a x = if a = s.role then s.height U x else h.ht n a x
  stay : ∀ a, a ≠ s.role → h.x (n+1) a = h.x n a
  order : ∀ r, s.delay q (h.x n s.role r) ≤ s.delay q (h.x (n+1) s.role r)
  load : ∀ r, (∑ a, h.ht (n+1) a (h.x (n+1) a r)) ≤ 4*U

structure Run (q U : ℕ) (l : Code m) : Prop where
  initial : h.Normal U 0
  instr : Along (h.Step q U) 0 l
  injective : ∀ n, n ≤ l.length → ∀ a, Function.Injective (h.x n a)

end History
end DSA.Hardness.Tests
