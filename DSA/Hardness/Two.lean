/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import DSA.Hardness.Actions

@[expose] public section

/-!
# Comparing bits with two heights

The short role grows and the tall role shrinks. When their order is
reversed we exchange and complement the bits. The two middle changes
exchange the normal heights before the last two restore them.
-/

namespace DSA.Hardness.Two
open Tests

variable {m q : ℕ}

def tall (a : Fin 4) : Bool := decide (a = 0 ∨ a = 2)

def complement (f : Bit m) : Bit m := ⟨fun x => 1-f.get x,0⟩

@[simp] theorem complement_get (f : Bit m) (x : Fin m) :
    (complement f).get x = 1 - f.get x := by
  simp [Bit.get,complement,Ranks.digit]

/-- Each action replaces one whole role, in rank order or by class. -/
structure Change (m : ℕ) where
  role : Fin 4
  delta : Fin m → ℕ
  byClass : Bool

def Change.span (s : Change m) : ℕ := if s.byClass then 2 else m

def Change.delay (s : Change m) (q : ℕ) (x : Fin m) :=
  if s.byClass then shift q s.role x else ordinary s.role x

def Change.height (s : Change m) (h : ℕ) (x : Fin m) := h + s.delta x

def six (a b : Fin 4) (f g : Bit m) : List (Change m) :=
  [⟨b,fun y => 1-g.get y,false⟩,⟨a,f.get,false⟩,
   ⟨b,fun _ => 0,false⟩,⟨a,fun _ => 1,false⟩,
   ⟨a,fun _ => 0,false⟩,⟨b,fun _ => 1,false⟩]

def switch (m : ℕ) : List (Change m) :=
  [⟨2,fun _ => 1,true⟩,⟨3,fun _ => 0,true⟩]

inductive Gate (m : ℕ) where
  | check (a b : Fin 4) (f g : Bit m)
  | link

def Gate.steps : Gate m → List (Change m)
  | .check a b f g =>
    if tall a then six b a (complement g) (complement f) else six a b f g
  | .link => switch m

def Gate.code : Gate m → Code m
  | .check a b f g => test a b f g
  | .link => sync m

def Gate.Valid : Gate m → Prop
  | .check a b _ _ => a.val+1 = b.val ∨ b.val+1 = a.val
  | .link => True

def Gate.Balanced : Gate m → Prop
  | .check _ _ f g => (∑ x, f.get x) = ∑ x, g.get x
  | .link => True

def steps (l : List (Gate m)) := l.flatMap Gate.steps

def code (l : List (Gate m)) := l.flatMap Gate.code

def enter (m L : ℕ) (a b : Fin 4) : List (Gate m) :=
  (List.range L).map fun j =>
    .check b a (rankBit m (L-(j+1))) (rankBit m (L-(j+1)))

def leave (m L : ℕ) (a b : Fin 4) : List (Gate m) :=
  (List.range L).map fun j => .check a b (rankBit m j) (rankBit m j)

variable (v W : Fin 3 → Fin m → Fin q)

def both (g : Fin 3) (j : ℕ) : List (Gate m) :=
  [.check 1 2 (report v g j) (report W g j),.check 2 1 (report W g j) (report v g j)]

def phase (L : ℕ) (g : Fin 3) : List (Gate m) :=
  enter m L 2 3 ++ (List.range L).flatMap (fun j => both v W g (L-(j+1))) ++ leave m L 2 3

def program (L : ℕ) : List (Gate m) :=
  enter m L 1 0 ++ phase v W L 0 ++ [.link] ++ phase v W L 1 ++ [.link] ++
    phase v W L 2 ++ leave m L 1 0

end DSA.Hardness.Two
