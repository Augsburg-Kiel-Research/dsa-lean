/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireCalendar
public import DSA.Hardness.Compile

import Mathlib.Tactic.FinCases

@[expose] public section

namespace DSA.Hardness.Wire
open Tests Ranks

namespace Code

def first (U a n : ℕ) : Pulse :=
  (1, if a = 0 then decide (n = 0 ∨ n = 4)
      else if a = 1 then decide (n = 0 ∨ n = 2 ∨ n = 3 ∨ n = 5)
      else if a = 2 then decide (n ≤ 3 ∨ n = 6)
      else decide (n ≤ 1 ∨ n = 7),0,
   if a = 0 then (if n < 4 then U+1 else U)
   else if a = 1 then (if n < 5 ∧ n ≠ 2 then U-1 else U)
   else if a = 2 then (if 0 < n ∧ n < 6 ∧ n ≠ 2 then U+1 else U)
   else (if 0 < n ∧ n < 7 then U-1 else U))

def tick (m a x k h : ℕ) : Pulse :=
  (m,decide (a=k),if k=1 ∨ k=2 then x else m-1-x,h)

def change (q U a x k : ℕ) : Pulse :=
  (2,decide (a=k),if k=1 ∨ k=2 then classCode q x else 1-classCode q x,U)

def test (m U a x b c i j : ℕ) :=
  [tick m a x c (U-j), tick m a x b (U+i), tick m a x b U, tick m a x c U]

def enter (L m U a x b c : ℕ) :=
  (List.range L).flatMap fun j =>
    test m U a x c b (digit x (L-(j+1))) (digit x (L-(j+1)))

def leave (L m U a x b c : ℕ) :=
  (List.range L).flatMap fun j => test m U a x b c (digit x j) (digit x j)

def both (m U a x y z j : ℕ) :=
  test m U a x 1 2 (digit y j) (digit z j) ++ test m U a x 2 1 (digit z j) (digit y j)

def phase (L m U a x y z : ℕ) :=
  enter L m U a x 2 3 ++
    (List.range L).flatMap (fun j => both m U a x y z (L-(j+1))) ++ leave L m U a x 2 3

def run (L m q U a x : ℕ) (f : ℕ → ℕ × ℕ) :=
  let check := fun i => phase L m U a x (f i).1 (f i).2
  let sync := [change q U a x 2,change q U a x 3]
  enter L m U a x 1 0 ++ check 0 ++ sync ++ check 1 ++ sync ++ check 2 ++ leave L m U a x 1 0

def plan (L m q U : ℕ) (f : ℕ → ℕ → ℕ × ℕ) (a x : ℕ) :=
  (List.range 8).map (first U a) ++ run L m q U a x (fun g => f g x)

variable {m q U L : ℕ} (a : Fin 4) (x : Fin m)

def encode (q U : ℕ) (s : Act m) : Pulse :=
  (s.span,decide (a=s.role),s.delay q x,s.height U x)

theorem first_eq (U n : ℕ) (a : Fin 4) :
    first U a.val n = (1, StartTable.replace n a, 0, StartTable.height U n a) := by
  fin_cases a <;> rfl

theorem test_eq (b c : Fin 4) (f g : Bit m) :
    (Tests.test b c f g).map (encode a x q U) =
      test m U a.val x.val b.val c.val (f.get x) (g.get x) := by
  have fe (k : Fin 4) : forward k = decide (k.val = 1 ∨ k.val = 2) := by
    fin_cases k <;> rfl
  have eq (k : Fin 4) : decide (a = k) = decide (a.val = k.val) := by
    simp [Fin.ext_iff]
  simp [Tests.test,encode,test,tick,Act.span,Act.delay,Act.height,ordinary,eq,fe]

theorem enter_eq (b c : Fin 4) :
    (Tests.enter m L b c).map (encode a x q U) = enter L m U a.val x.val b.val c.val := by
  simp only [Tests.enter,List.map_flatMap,test_eq,Tests.rankBit,Bit.get,enter]

theorem leave_eq (b c : Fin 4) :
    (Tests.leave m L b c).map (encode a x q U) = leave L m U a.val x.val b.val c.val := by
  simp only [Tests.leave,List.map_flatMap,test_eq,Tests.rankBit,Bit.get,leave]

variable (v W : Fin 3 → Fin m → Fin q)

theorem phase_eq (g : Fin 3) :
    (Tests.phase v W L g).map (encode a x q U) =
      phase L m U a.val x.val (v g x).val (W g x).val := by
  simp only [Tests.phase,List.map_append,enter_eq,leave_eq,Tests.values,List.map_flatMap,
    Tests.both,test_eq,report,Bit.get,phase,both]
  rfl

theorem sync_eq :
    (Tests.sync m).map (encode a x q U) =
      [change q U a.val x.val 2,change q U a.val x.val 3] := by
  fin_cases a <;> rfl

end Code
end DSA.Hardness.Wire
