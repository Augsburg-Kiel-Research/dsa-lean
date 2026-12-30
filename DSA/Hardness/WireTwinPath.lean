/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WirePlan

@[expose] public section

/-!
# Reading a bisection address from an issuing step

Each doubled rank follows one row of pairs (room, offset). The first
eight entries are the initialization. A comparison shifts a common
boundary within the room. A class change updates the two coordinate
roles in successive steps. Only the original rank supplies report bits.
-/

namespace DSA.Hardness.Wire.Twin
open Ranks

abbrev Point := ℕ × ℕ
abbrev Reports := ℕ → ℕ → ℕ × ℕ
abbrev Back := ℕ → ℕ → ℕ

def home (a y g h : ℕ) := if a = 2 then g else if a = 3 then h else y

def first (U a n : ℕ) : ℕ :=
  if a = 0 then 0
  else if a = 1 then (if n < 5 then U+1 else U)
  else if a = 2 then (if n = 2 then 2*U+1 else 2*U)
  else if 0 < n ∧ n < 7 then 3*U+1 else 3*U

def slide (U a b c i j : ℕ) : ℕ :=
  if a = b then (if c < b then a*U-i else a*U)
  else if a = c then (if b < c then a*U+j else a*U)
  else a*U

def test (U a r b c i j : ℕ) : List Point :=
  [(r,slide U a b c 0 j),(r,slide U a b c i j),(r,slide U a b c 0 j),(r,a*U)]

def enter (L U a r x b c : ℕ) :=
  (List.range L).flatMap fun j =>
    test U a r c b (digit x (L-(j+1))) (digit x (L-(j+1)))

def leave (L U a r x b c : ℕ) :=
  (List.range L).flatMap fun j => test U a r b c (digit x j) (digit x j)

def both (U a r y z j : ℕ) :=
  test U a r 1 2 (digit y j) (digit z j) ++ test U a r 2 1 (digit z j) (digit y j)

def phase (L U a r x y z : ℕ) :=
  enter L U a r x 2 3 ++
    (List.range L).flatMap (fun j => both U a r y z (L-(j+1))) ++ leave L U a r x 2 3

def sync (U a y g h : ℕ) : List Point :=
  [(home a y h g,a*U),(home a y h h,a*U)]

def run (L U a x y : ℕ) (f : ℕ → ℕ × ℕ) (back : ℕ → ℕ) :=
  let room := fun g => home a y (back g) (back g)
  let check := fun g => phase L U a (room g) x (f g).1 (f g).2
  enter L U a (room 0) x 1 0 ++ check 0 ++ sync U a y (back 0) (back 1) ++
    check 1 ++ sync U a y (back 1) (back 2) ++ check 2 ++ leave L U a (room 2) x 1 0

def points (L U : ℕ) (f : Reports) (back : Back) (a x y : ℕ) :=
  (List.range 8).map (fun n => (home a y (back 0 y) (back 0 y),first U a n)) ++
    run L U a x y (fun g => f g x) (fun g => back g y)

def atStep (L U : ℕ) (f : Reports) (back : Back) (n a x j : ℕ) :=
  (points L U f back a x (j+2*x)).getD n (0,0)

/-- Pair the doubled rooms and leave one blue block between consecutive pairs. -/
def address (U : ℕ) (p : Point) := 2*(p.1/2)*(2*(4*U)) + (p.1%2*(4*U)+p.2)

def bottom (L U : ℕ) (f : Reports) (back : Back) (n a x j : ℕ) :=
  address U (atStep L U f back n a x j)

end DSA.Hardness.Wire.Twin
