/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.CompileCounts
public import DSA.Hardness.Seat

@[expose] public section

/-!
## Witnesses for consecutive test instructions

A frame specifies the room, address and height for each role and rank.
A path keeps the addresses of continuing requests fixed. It also checks
the timing of a replacement when the old and new ranks in one room differ.
-/

namespace DSA.Hardness.Tests
open Spacing

structure Frame (m : ℕ) where
  home : Fin 4 → Equiv.Perm (Fin m)
  offset : Fin 4 → Fin m → ℕ
  height : Fin 4 → Fin m → ℕ

namespace Frame

variable {m q U : ℕ}

structure Valid (U : ℕ) (F : Frame m) : Prop where
  inside : ∀ a x, F.offset a x + F.height a x ≤ 4*U
  apart : ∀ a b, a ≠ b → ∀ x y, F.home a x = F.home b y →
    Separate (F.offset a x) (F.height a x) (F.offset b y) (F.height b y)

structure Move (q U : ℕ) (s : Act m) (F G : Frame m) : Prop where
  change : ∀ a x, G.height a x = if a = s.role then s.height U x else F.height a x
  stay : ∀ a, a ≠ s.role → G.home a = F.home a ∧ G.offset a = F.offset a
  synchronous : ∀ a x y, F.home a x = G.home a y → s.delay q x = s.delay q y
  valid : G.Valid U

inductive Path (q U : ℕ) : Frame m → Code m → Frame m → Prop
  | nil (F : Frame m) : Path q U F [] F
  | cons {F G H : Frame m} {s : Act m} {l : Code m} :
      Move q U s F G → Path q U G l H → Path q U F (s::l) H

variable {F G H : Frame m} {l l' : Code m}

theorem Path.append (h : Path q U F l G) (h' : Path q U G l' H) :
    Path q U F (l ++ l') H := by
  induction h with
  | nil => exact h'
  | cons step _ ih => exact .cons step (ih h')

theorem loop (js : List ℕ) (body : ℕ → Code m)
    (ok : ∀ i, Path q U F (body i) F) : Path q U F (js.flatMap body) F := by
  induction js with
  | nil => exact .nil _
  | cons i js ih => exact (ok i).append ih

/-- An instruction path supplies a frame at every checkpoint, numbered
from the last checkpoint of the initialization. -/
theorem Path.frames (h : Path q U F l G) :
    ∃ f : ℕ → Frame m, f 0 = F ∧
      ∀ n s, l[n]? = some s → Move q U s (f n) (f (n+1)) := by
  induction h with
  | nil F => exact ⟨fun _ => F, rfl, fun n s he => by simp at he⟩
  | @cons F G H s l step _ ih =>
    obtain ⟨f, hf, moves⟩ := ih
    refine ⟨fun n => Nat.casesOn n F f, rfl, ?_⟩
    rintro (n | n) t he
    · simp at he
      subst t
      change Move q U s F (f 0)
      rw [hf]
      exact step
    · exact moves n t (by simpa using he)

abbrev Map (m : ℕ) := Fin 4 → Equiv.Perm (Fin m)

/-- Between comparisons the four roles occupy their ordinary blocks. -/
def normal (U : ℕ) (ρ : Map m) : Frame m where
  home := ρ
  offset a _ := a.val*U
  height _ _ := U

theorem block_le {i j : ℕ} (h : i < j) : i*U+U ≤ j*U := by
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ h

theorem normal_valid (U : ℕ) (ρ : Map m) : (normal U ρ).Valid U := by
  constructor
  · intro a x
    exact block_le a.isLt
  · intro a b hne x y _
    rcases lt_or_gt_of_ne hne with h | h
    · exact .inl (block_le h)
    · exact .inr (block_le h)

end Frame
end DSA.Hardness.Tests
