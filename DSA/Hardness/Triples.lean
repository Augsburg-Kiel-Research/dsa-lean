/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Function.Iterate

@[expose] public section

/-!
# The matching instance before padding

An occurrence is a position, so repeated literals keep distinct indices.
The Boolean want gives the truth value satisfying a literal. The three
kinds of rows are cycle choices, first completions, and free completions.
The second and third coordinate sets are separate copies of Slot.
-/

namespace DSA.Hardness.Triples
open Finset

abbrev Occ (M : ℕ) := Fin M × Fin 3
abbrev Row (M : ℕ) := (Occ M × Bool) ⊕ (Occ M ⊕ (Occ M × Bool × Bool))
abbrev Token (M : ℕ) := Occ M × Bool
abbrev Slot (M : ℕ) := Occ M ⊕ (Fin M ⊕ (Fin M × Bool))

structure Formula (M V : ℕ) where
  var : Occ M → Fin V
  want : Occ M → Bool

variable {M V : ℕ} (F : Formula M V)

def Formula.Satisfies (f : Formula M V) (a : Fin V → Bool) : Prop :=
  ∀ c : Fin M, ∃ j : Fin 3, a (f.var (c,j)) = f.want (c,j)

def Formula.violated (f : Formula M V) (a : Fin V → Bool) : Finset (Fin M) :=
  univ.filter (fun c => ∀ j : Fin 3, a (f.var (c,j)) ≠ f.want (c,j))

def Formula.Bounded (f : Formula M V) (b : ℕ) : Prop :=
  ∀ v, (univ.filter (fun i => f.var i = v)).card ≤ b

structure Cycle (f : Formula M V) where
  next : Equiv.Perm (Occ M)
  same : ∀ i, f.var (next i) = f.var i
  reach : ∀ i j, f.var i = f.var j → ∃ n : ℕ, (next^[n]) i = j

def cyc (i : Occ M) (b : Bool) : Row M := .inl (i,b)
def first (i : Occ M) : Row M := .inr (.inl i)
def free (i : Occ M) (k b : Bool) : Row M := .inr (.inr (i,k,b))

def X : Row M → Token M
  | .inl (i,b) => (i,b)
  | .inr (.inl i) => (i,!F.want i)
  | .inr (.inr (i,_,b)) => (i,b)

def Y : Row M → Slot M
  | .inl (i,_) => .inl i
  | .inr (.inl i) => .inr (.inl i.1)
  | .inr (.inr (i,k,_)) => .inr (.inr (i.1,k))

def Z (C : Cycle F) : Row M → Slot M
  | .inl (i,b) => .inl (if b then C.next i else i)
  | .inr (.inl i) => .inr (.inl i.1)
  | .inr (.inr (i,k,_)) => .inr (.inr (i.1,k))

structure Matching (C : Cycle F) (A : Finset (Row M)) : Prop where
  x : Set.InjOn (X F) ↑A
  y : Set.InjOn (Y (M := M)) ↑A
  z : Set.InjOn (Z F C) ↑A

theorem row_card : Fintype.card (Row M) = 21*M := by
  simp [Row, Occ]
  omega

theorem token_card : Fintype.card (Token M) = 6*M := by
  simp [Token, Occ]
  omega

theorem slot_card : Fintype.card (Slot M) = 6*M := by
  simp [Slot, Occ]
  omega

end DSA.Hardness.Triples
