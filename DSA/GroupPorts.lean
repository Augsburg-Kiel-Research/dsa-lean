/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupAmount

@[expose] public section

namespace DSA.RAM.Grouping
open Exact Exact.Term
open scoped DSA.RAM.Block


namespace Frames

variable {m n v : Mem} {I : Words} {B i j k l a d r x y h R N : ℕ}
    {u t : Fin 8} {o : Fin 3} {b : Bool}

/-- Ports 0, 1, 2 denote the work area, the left child and the right
child. Each has five scalar fields followed by three variable-length
fields. A frame stores the data in work area order. -/
def start (o : Fin 3) : Fin 8 → ℕ :=
  ![![30,31,1,43,34,144,143,152],
    ![30,38,1,44,47,145,148,153],
    ![38,31,1,45,49,146,150,154]] o

def width (l k R : ℕ) : Fin 8 → ℕ := ![1,1,1,1,1,l,k,R+1]

def cell (a : ℕ) (o : Fin 3) (t : Fin 8) (i : ℕ) := a + start o t + 32*i

def target (a l k R : ℕ) (z : ℕ) : Prop :=
  z = 51 ∨ ∃ t i, i < width l k R t ∧ z = cell a 0 t i

theorem short (o : Fin 3) (t : Fin 8) : start o t ≤ 154 :=
  (by decide : ∀ o t, start o t ≤ 154) o t

theorem positive (o : Fin 3) (t : Fin 8) : 0 < start o t :=
  (by decide : ∀ o t, 0 < start o t) o t

theorem different (e : cell a 0 t i = cell a 0 u j) : t = u := by
  have hh : ∀ t u, start 0 t % 32 = start 0 u % 32 → t = u := by decide
  apply hh
  unfold cell at e
  omega

theorem width_le (hl : l ≤ N) (hk : k ≤ N) (t : Fin 8) : width l k R t ≤ N+R+1 := by
  have : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := (by decide : ∀ t : Fin 8, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7) t
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [width] <;> omega

theorem below (hl : l ≤ N) (hk : k ≤ N) (hi : i < width l k R t) :
    cell a o t i < a + basePtr N R := by
  have := hi.trans_le (width_le hl hk t)
  have := short o t
  unfold cell basePtr slots loc
  omega

def side (b : Bool) (x : ℕ) := if b then x else 0
def ptr (b : Bool) := if b then reg 57 else E.lit 0

def whereAt (b : Bool) (o : Fin 3) (t : Fin 8) :=
  ptr b + E.lit (start o t) + E.lit 32 * reg 51

def spanOf (b : Bool) (o : Fin 3) (t : Fin 8) : E :=
  if t = 5 then .get (ptr b + E.lit (start o 3))
  else if t = 6 then .get (ptr b + E.lit (start o 4))
  else if t = 7 then reg 52 else .lit 1

def sendField (b : Bool) (o : Fin 3) (t : Fin 8) :=
  transfer (spanOf (!b) o t) (whereAt b 0 t) (.get (whereAt (!b) o t))

def sendFields (b : Bool) (o : Fin 3) (ts : List (Fin 8)) :=
  ts.foldr (fun t rest => sendField b o t ▷ rest) .skip

def carry (b : Bool) (o : Fin 3) := sendFields b o [0,1,2,3,4,5,6,7]

theorem term_ptr (b : Bool) (hx : m 57 = x) : Term B I m (ptr b) (side b x) := by
  cases b
  · exact lit 0
  · exact register hx

theorem term_cell (b : Bool) (o : Fin 3) (t : Fin 8) (hx : m 57 = x) (hi : m 51 = i) :
    Term B I m (whereAt b o t) (cell (side b x) o t i) :=
  ((term_ptr b hx).add (lit (start o t))).add ((lit 32).mul (register hi))

set_option maxHeartbeats 1500000 in
theorem fits (b : Bool) (o : Fin 3) (t : Fin 8) :
    Fit (spanOf (!b) o t) ∧ Fit (whereAt b 0 t) ∧ Fit (.get (whereAt (!b) o t)) := by
  revert b o t
  decide +kernel

end Frames
end DSA.RAM.Grouping
