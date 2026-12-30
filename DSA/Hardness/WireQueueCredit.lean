/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireQueuePad
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

@[expose] public section

namespace DSA.Hardness.Wire.QueueSearch
open Machine Turing.MultiTapeTM ComputableInPolyTime

/-!
## Simulating all trials with one allocation

The common unary budget bounds the parameter register, the doubling count
and the actual unary budget of each trial. Capping all three registers also
ensures polynomial time on inputs with insufficient space.
-/

open Batch.Code.Credit

def allowance (B d : ℕ) := min B (2 ^ min B (turns d))

theorem allowance_time {α : Type} {e : α ↪ List Bool} {B d : α → ℕ}
    (hB : ComputableInPolyTime B e encUnary) (hd : ComputableInPolyTime d e encNat) :
    ComputableInPolyTime (fun x => allowance (B x) (d x)) e encUnary :=
  binary_min_unary' hB (binary_two_pow.comp (binary_min_unary' hB (turns_time.comp hd)))

theorem budget_mono {d D : ℕ} (h : d ≤ D) : Batch.budget d ≤ Batch.budget D :=
  Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ h) (Nat.succ_le_succ (DSA.Queue.log_mono h)))

theorem allowance_eq {B d : ℕ} (h : Batch.budget d ≤ B) :
    allowance B d = Batch.budget d := by
  have ht : turns d < Batch.budget d := Nat.lt_two_pow_self
  rw [allowance,min_eq_right (ht.le.trans h)]
  exact min_eq_right h

def data (B : ℕ) (w : Tape) := (min B (Batch.Fast.parameter w),w)

def bounded (B : ℕ) (w : Tape) :=
  Batch.Fast.dispatch (allowance B (Batch.Fast.degree (data B w)),data B w)

theorem bounded_time {α : Type} {e : α ↪ List Bool} {B : α → ℕ} {w : α → Tape}
    (hB : ComputableInPolyTime B e encUnary) (hw : ComputableInPolyTime w e encBits) :
    ComputableInPolyTime (fun x => bounded (B x) (w x)) e encBits := by
  have hd := (binary_min_unary' hB (Batch.Fast.parameter_time.comp hw)).prod hw
  exact Batch.Fast.dispatch_time.comp ((allowance_time hB (Batch.Fast.degree_time.comp hd)).prod hd)

theorem bounded_eq {D : ℕ} {w : Tape} (h : Batch.Fast.param w ≤ D) :
    bounded (Batch.budget D) w = Batch.Fast.machine w := by
  have hD : D ≤ turns D := by
    unfold turns
    exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 2709)).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hs : Batch.Fast.parameter w ≤ Batch.budget D :=
    (le_trans (le_max_left _ _) h).trans (hD.trans Nat.lt_two_pow_self.le)
  have he : data (Batch.budget D) w = (Batch.Fast.parameter w,w) := by
    rw [data,min_eq_right hs]
  rw [bounded,he,← Batch.Fast.param,allowance_eq (budget_mono h)]
  rfl

end DSA.Hardness.Wire.QueueSearch
