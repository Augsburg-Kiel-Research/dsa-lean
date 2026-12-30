/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.ArityCount
public import DSA.Hardness.ArityTimePhase

@[expose] public section

/-!
# Disjoint windows at a long phase

The windows and all starts are in absolute addresses. A job that meets
one of the windows must fit entirely inside that window.
-/

namespace DSA.Hardness.Arity.Phase
open Finset
open Spacing.Division.Kind

variable {ι : Type} {H r a D : ℕ} {B : Grid.Band ι H} {blocked source : Finset ℕ}
    (P : Phase B r a D blocked source)

structure Tight (lo hi : ℕ → ℕ) (T : Finset ℕ) : Prop where
  low : ∀ x ∈ T, lo x + 21*r*a ≤ hi x
  high : ∀ x ∈ T, hi x < lo x + 21*r*a+a
  inside : ∀ x ∈ T, lo x ≤ x ∧ x < hi x ∧ x ∈ source
  chamber : ∀ x ∈ T, ∃ i, (B.c i).lo ≤ lo x ∧ hi x ≤ (B.c i).hi
  apart : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → hi x ≤ lo y ∨ hi y ≤ lo x
  clear : ∀ x ∈ T, Disjoint (Ico (lo x) (hi x)) blocked
  cut : ∀ x ∈ T, ∀ p : Piece r, ∀ y ∈ P.row p,
    y + units p*a ≤ lo x ∨ hi x ≤ y ∨ lo x ≤ y ∧ y + units p*a ≤ hi x

def census (lo hi : ℕ → ℕ) (T : Finset ℕ) : Census ℕ r where
  n := source.card
  tested := T
  firstHoles x := (Ico (lo x) (hi x) ∩ P.holes 1).card
  terminals x := (Ico (lo x) (hi x) ∩ P.row terminal).card
  holes i k x := (Ico (lo x) (hi x) ∩ P.holes (1+(5*i.val+k.val))).card
  heads i x := (Ico (lo x) (hi x) ∩ P.row (current i)).card
  merged i x := (Ico (lo x) (hi x) ∩ P.row (part i .parent)).card

variable {lo hi : ℕ → ℕ} {T : Finset ℕ}

def Success (lo hi : ℕ → ℕ) (i : Stage r) (x : ℕ) : Prop :=
  ∃ l u h p q t : ℕ, lo x ≤ l ∧ u ≤ hi x ∧
    (∀ j ∈ Head.Timed.fixed i, ∀ y ∈ P.row j, y < l ∨ u ≤ y) ∧
    Ico (lo x) (hi x) ∩ P.row (current i) = {h} ∧
    Ico (lo x) (hi x) ∩ P.row (part i first) = {p} ∧
    Ico (lo x) (hi x) ∩ P.row (part i last) = {q} ∧
    Ico (lo x) (hi x) ∩ P.row (part i second) = {t} ∧
    h ∈ Ico l u ∧ p ∈ Ico l u ∧ q ∈ Ico l u ∧ t ∈ Ico l u ∧
    ((p < q ∧ q < t) ∨ (t < q ∧ q < p))

end DSA.Hardness.Arity.Phase
