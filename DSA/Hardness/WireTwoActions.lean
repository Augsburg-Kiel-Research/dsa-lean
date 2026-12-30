/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireActions
public import DSA.Hardness.TwoCompileCounts
import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# The two-height calendar as a sequence of pulses

The seventeen initialization checkpoints use a fixed lookup table.
A comparison starts by shrinking the tall role. When the first role is
tall, exchange the two roles and complement both bits.
-/

namespace DSA.Hardness.Wire.TwoCode
open Tests Ranks
open DSA.Hardness.Wire.Code (tick change)

def initEntry (z : Fin 4 × Fin 17) : Bool × ℕ :=
  (SwapTable.replace z.2.val z.1, SwapTable.bonus z.2.val z.1)

def first (U a n : ℕ) : Pulse :=
  let v := initEntry (⟨a%4, Nat.mod_lt _ (by decide)⟩, ⟨n%17, Nat.mod_lt _ (by decide)⟩)
  (1,v.1,0,U + v.2)

def six (m U a x b c i j : ℕ) :=
  [tick m a x c (U+(1-j)), tick m a x b (U+i), tick m a x c U,
   tick m a x b (U+1), tick m a x b U, tick m a x c (U+1)]

def test (m U a x b c i j : ℕ) :=
  if b = 0 ∨ b = 2 then six m U a x c b (1-j) (1-i)
  else six m U a x b c i j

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
  let sync := [change q (U+1) a x 2,change q U a x 3]
  enter L m U a x 1 0 ++ check 0 ++ sync ++ check 1 ++ sync ++ check 2 ++ leave L m U a x 1 0

def plan (L m q U : ℕ) (f : ℕ → ℕ → ℕ × ℕ) (a x : ℕ) :=
  (List.range 17).map (first U a) ++ run L m q U a x (fun g => f g x)

variable {m q U L : ℕ} (a : Fin 4) (x : Fin m)

def encode (q U : ℕ) (s : Two.Change m) : Pulse :=
  (s.span,decide (a=s.role),s.delay q x,s.height U x)

theorem first_eq (U n : ℕ) (a : Fin 4) (hn : n < 17) :
    first U a.val n = (1, SwapTable.replace n a, 0, SwapTable.height U n a) := by
  have ha : (⟨a.val%4,Nat.mod_lt _ (by decide)⟩ : Fin 4) = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
  simp only [first, initEntry, ha, Nat.mod_eq_of_lt hn, SwapTable.height]

theorem six_eq (b c : Fin 4) (f g : Bit m) :
    (Two.six b c f g).map (encode a x q U) =
      six m U a.val x.val b.val c.val (f.get x) (g.get x) := by
  have fe (k : Fin 4) : forward k = decide (k.val = 1 ∨ k.val = 2) := by
    fin_cases k <;> rfl
  have eq (k : Fin 4) : decide (a = k) = decide (a.val = k.val) := by
    simp [Fin.ext_iff]
  simp [Two.six,encode,six,tick,Two.Change.span,Two.Change.delay,Two.Change.height,ordinary,eq,fe]

theorem test_eq (b c : Fin 4) (f g : Bit m) :
    (Two.Gate.check b c f g).steps.map (encode a x q U) =
      test m U a.val x.val b.val c.val (f.get x) (g.get x) := by
  have hb : Two.tall b = decide (b.val = 0 ∨ b.val = 2) := by fin_cases b <;> rfl
  simp only [Two.Gate.steps, hb, decide_eq_true_eq, test]
  split <;> simp only [six_eq, Two.complement_get]

theorem enter_eq (b c : Fin 4) :
    (Two.steps (Two.enter m L b c)).map (encode a x q U) =
      enter L m U a.val x.val b.val c.val := by
  simp only [Two.steps,Two.enter,List.flatMap_map,List.map_flatMap,test_eq,
    Tests.rankBit,Bit.get,enter]

theorem leave_eq (b c : Fin 4) :
    (Two.steps (Two.leave m L b c)).map (encode a x q U) =
      leave L m U a.val x.val b.val c.val := by
  simp only [Two.steps,Two.leave,List.flatMap_map,List.map_flatMap,test_eq,
    Tests.rankBit,Bit.get,leave]

theorem steps_append (l r : List (Two.Gate m)) :
    Two.steps (l ++ r) = Two.steps l ++ Two.steps r := by
  simp only [Two.steps, List.flatMap_append]

variable (v W : Fin 3 → Fin m → Fin q)

theorem phase_eq (g : Fin 3) :
    (Two.steps (Two.phase v W L g)).map (encode a x q U) =
      phase L m U a.val x.val (v g x).val (W g x).val := by
  simp only [Two.phase,steps_append,List.map_append,enter_eq,leave_eq,phase]
  simp only [Two.steps,List.flatMap_assoc,Two.both,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,List.map_flatMap,List.map_append,test_eq,report,Bit.get,both]
  rfl

theorem sync_eq :
    (Two.steps [(.link : Two.Gate m)]).map (encode a x q U) =
      [change q (U+1) a.val x.val 2,change q U a.val x.val 3] := by
  fin_cases a <;> rfl

end DSA.Hardness.Wire.TwoCode
