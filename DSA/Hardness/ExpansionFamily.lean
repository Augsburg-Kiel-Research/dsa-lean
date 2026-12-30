/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.ExpansionContract
public import Mathlib.Data.Nat.Log

@[expose] public section

/-!
## Choosing a graph at each occurrence count

Number copies of the same variable in clause order. Use the first
tower level with enough vertices, then move the row index into the
label. Empty and singleton fibers only need loops.
-/

namespace DSA.Hardness.Expansion
open Triples Triples.Occurrence Triples.OccurrenceOrder

variable {b n d : ℕ}

def level (b n : ℕ) := Nat.clog b n - 1

theorem level_size (hb : 1 < b) (hn : 1 < n) :
    n ≤ b^(level b n+1) ∧ b^(level b n+1) ≤ b*n := by
  have pos := Nat.clog_pos hb hn
  constructor
  · rw [level,Nat.sub_add_cancel pos]
    exact Nat.le_pow_clog hb n
  · rw [Nat.pow_succ']
    exact Nat.mul_le_mul_left b (Nat.pow_pred_clog_lt_self b hn).le

structure Sequence (b d : ℕ) where
  radix : 1 < b
  next : ∀ i : ℕ, Equiv.Perm (Fin (b^(i+1)) × Fin d)
  sym : ∀ i, Function.Involutive (next i)
  expands : ∀ i, Expands (next i)

namespace Sequence

variable (s : Sequence b d) {V : Type} (e : Fin n ≃ V)

def rotate : Equiv.Perm (V × Fin (b*d)) :=
  if hn : 1 < n then
    contract e (level_size s.radix hn).2 (s.next (level b n)) (s.sym _)
  else Equiv.refl _

theorem rotate_expands [Fintype V] [DecidableEq V] : Expands (s.rotate e) := by
  unfold rotate
  split
  · rename_i hn
    exact contract_expands _ _ _ _ (level_size s.radix hn).1 (s.expands _)
  · intro S h
    rw [← Fintype.card_congr e,Fintype.card_fin] at h
    omega

def order {M W : ℕ} (F : Formula M W) (x : Fin W) :
    Fin (positions F x).card ≃ Fiber F x :=
  ((positions F x).orderIsoOfFin rfl).toEquiv.trans (decode F x)

def graph {M W : ℕ} (F : Formula M W) : Graph F (b*d) where
  rot x := s.rotate (order F x)
  expansion x := s.rotate_expands (order F x)

end Sequence
end DSA.Hardness.Expansion
