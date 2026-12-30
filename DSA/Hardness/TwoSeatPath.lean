/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Two
public import DSA.Hardness.SwapTable
public import DSA.Hardness.Seat
public import DSA.Hardness.Routing

@[expose] public section

/-!
## Placements along the two-height program

A rank may occur in several copies. Each role permutes these labeled
copies onto the rooms. The replacement times and heights depend only
on the underlying ranks. The placement is allowed to distinguish copies.
-/

namespace DSA.Hardness.Two
open Spacing

abbrev Index (m k : ℕ) := Fin m × Fin k
abbrev Routing (m k : ℕ) := Fin 4 → Equiv.Perm (Index m k)

structure Frame (m k : ℕ) where
  home : Routing m k
  offset : Fin 4 → Index m k → ℕ
  height : Fin 4 → Index m k → ℕ

namespace Frame

variable {m q k h : ℕ}

structure Valid (h : ℕ) (F : Frame m k) : Prop where
  inside : ∀ a x, F.offset a x + F.height a x ≤ 4*h+2
  apart : ∀ a b, a ≠ b → ∀ x y, F.home a x = F.home b y →
    Separate (F.offset a x) (F.height a x) (F.offset b y) (F.height b y)

structure Move (q h : ℕ) (s : Change m) (F G : Frame m k) : Prop where
  change : ∀ a x, G.height a x = if a = s.role then s.height h x.1 else F.height a x
  stay : ∀ a, a ≠ s.role → G.home a = F.home a ∧ G.offset a = F.offset a
  synchronous : ∀ a x y, F.home a x = G.home a y → s.delay q x.1 = s.delay q y.1
  valid : G.Valid h

inductive Path (q h : ℕ) : Frame m k → List (Change m) → Frame m k → Prop
  | nil (F : Frame m k) : Path q h F [] F
  | cons {F G H : Frame m k} {s : Change m} {l : List (Change m)} :
      Move q h s F G → Path q h G l H → Path q h F (s::l) H

variable {F G H : Frame m k} {l l' : List (Change m)}

theorem Path.append (p : Path q h F l G) (p' : Path q h G l' H) :
    Path q h F (l ++ l') H := by
  induction p with
  | nil => exact p'
  | cons step _ ih => exact .cons step (ih p')

theorem Path.join {s t : List (Gate m)} (p : Path q h F (steps s) G)
    (p' : Path q h G (steps t) H) : Path q h F (steps (s ++ t)) H := by
  simpa only [steps, List.flatMap_append] using p.append p'

theorem loop (js : List ℕ) (body : ℕ → List (Gate m))
    (ok : ∀ i, Path q h F (steps (body i)) F) :
    Path q h F (steps (js.flatMap body)) F := by
  induction js with
  | nil => exact .nil _
  | cons i js ih => exact (ok i).join ih

theorem loop_one (js : List ℕ) (body : ℕ → Gate m)
    (ok : ∀ i, Path q h F (body i).steps F) :
    Path q h F (steps (js.map body)) F := by
  induction js with
  | nil => exact .nil _
  | cons i js ih => exact (ok i).append ih

/-- A frame at every checkpoint, numbered from the end of initialization. -/
theorem Path.frames (p : Path q h F l G) :
    ∃ f : ℕ → Frame m k, f 0 = F ∧
      ∀ n s, l[n]? = some s → Move q h s (f n) (f (n+1)) := by
  induction p with
  | nil F => exact ⟨fun _ => F, rfl, fun n s he => by simp at he⟩
  | @cons F G H s l step _ ih =>
    obtain ⟨f, hf, moves⟩ := ih
    refine ⟨fun n => Nat.casesOn n F f, rfl, ?_⟩
    rintro (n | n) t he
    · simp at he
      subst t
      change Move q h s F (f 0)
      rw [hf]
      exact step
    · exact moves n t (by simpa using he)

def initial (h : ℕ) (ρ : Routing m k) (n : ℕ) : Frame m k where
  home := ρ
  offset a _ := SwapTable.offset h n a
  height a _ := SwapTable.height h n a

theorem initial_valid (hh : 3 ≤ h) (ρ : Routing m k) (n : ℕ) :
    (initial h ρ n).Valid h :=
  ⟨fun a _ => SwapTable.inside hh n a, fun a b e _ _ _ => SwapTable.apart hh n a b e⟩

abbrev normal (h : ℕ) (ρ : Routing m k) := initial h ρ 0

theorem initial_end (h : ℕ) (ρ : Routing m k) : initial h ρ 16 = normal h ρ := by
  unfold normal initial
  congr 1

end Frame
end DSA.Hardness.Two
