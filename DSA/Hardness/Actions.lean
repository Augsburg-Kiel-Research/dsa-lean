/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import DSA.Hardness.Calendar
public import DSA.Hardness.StartTable

@[expose] public section

/-!
# The instruction sequence for three test heights

The first action follows checkpoint 8. Each comparison shrinks the
second role, enlarges the first, and undoes both changes in reverse
order. A class change replaces one coordinate role in two events.
The arguments of an instruction are functions of ranks, never of a
matching or a packing.
-/

namespace DSA.Hardness.Tests
open Ranks

structure Bit (m : ℕ) where
  value : Fin m → ℕ
  index : ℕ

variable {m q U L : ℕ}

def Bit.get (b : Bit m) (x : Fin m) := digit (b.value x) b.index

theorem Bit.bound (b : Bit m) (x : Fin m) : b.get x ≤ 1 := by
  unfold get digit
  omega

inductive Mode (m : ℕ) where
  | lower (b : Bit m)
  | raise (b : Bit m)
  | normal
  | change

structure Act (m : ℕ) where
  role : Fin 4
  mode : Mode m

def Act.height (s : Act m) (U : ℕ) (x : Fin m) :=
  match s.mode with
  | .lower b => U - b.get x
  | .raise b => U + b.get x
  | _ => U

def forward (a : Fin 4) : Bool := decide (a = 1 ∨ a = 2)

def ordinary (a : Fin 4) (x : Fin m) := if forward a then x.val else m-1-x.val

def shift (q : ℕ) (a : Fin 4) (x : Fin m) :=
  if forward a then classCode q x.val else 1 - classCode q x.val

def Act.span (s : Act m) : ℕ :=
  match s.mode with
  | .change => 2
  | _ => m

def Act.delay (s : Act m) (q : ℕ) (x : Fin m) : ℕ :=
  match s.mode with
  | .change => shift q s.role x
  | _ => ordinary s.role x

theorem Act.bounds (s : Act m) (U : ℕ) (x : Fin m) :
    U-1 ≤ s.height U x ∧ s.height U x ≤ U+1 := by
  unfold height
  cases s.mode with
  | lower b | raise b => have := b.bound x; simp only; omega
  | normal | change => simp

theorem Act.early (s : Act m) (q : ℕ) (x : Fin m) : s.delay q x < s.span := by
  have ho : ordinary s.role x < m := by unfold ordinary; split <;> omega
  have hs : shift q s.role x < 2 := by unfold shift classCode; split_ifs <;> omega
  unfold delay span
  cases s.mode <;> first | exact ho | exact hs

theorem Act.duration (s : Act m) (hm : 0 < m) : 0 < s.span := by
  unfold span
  cases s.mode <;> first | exact hm | exact (by decide : 0 < 2)

abbrev Code (m : ℕ) := List (Act m)

def test (a b : Fin 4) (f g : Bit m) : Code m :=
  [⟨b,.lower g⟩,⟨a,.raise f⟩,⟨a,.normal⟩,⟨b,.normal⟩]

def sync (m : ℕ) : Code m := [⟨2,.change⟩,⟨3,.change⟩]

def rankBit (m j : ℕ) : Bit m := ⟨Fin.val,j⟩

def enter (m L : ℕ) (a b : Fin 4) : Code m :=
  (List.range L).flatMap fun j =>
    test b a (rankBit m (L-(j+1))) (rankBit m (L-(j+1)))

def leave (m L : ℕ) (a b : Fin 4) : Code m :=
  (List.range L).flatMap fun j => test a b (rankBit m j) (rankBit m j)

variable (v W : Fin 3 → Fin m → Fin q)

def report (v : Fin 3 → Fin m → Fin q) (g : Fin 3) (j : ℕ) : Bit m :=
  ⟨fun x => (v g x).val,j⟩

def both (g : Fin 3) (j : ℕ) : Code m :=
  test 1 2 (report v g j) (report W g j) ++ test 2 1 (report W g j) (report v g j)

def values (L : ℕ) (g : Fin 3) : Code m :=
  (List.range L).flatMap fun j => both v W g (L-(j+1))

def phase (L : ℕ) (g : Fin 3) : Code m :=
  enter m L 2 3 ++ values v W L g ++ leave m L 2 3

def program (L : ℕ) : Code m :=
  enter m L 1 0 ++ phase v W L 0 ++ sync m ++ phase v W L 1 ++ sync m ++
    phase v W L 2 ++ leave m L 1 0

end DSA.Hardness.Tests
