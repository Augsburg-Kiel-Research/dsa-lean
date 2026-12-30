/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Address segments and protected sets

A family is a finite set of distinct positions. At a cut we test
strict interior membership. Depth uses the half-open convention.
-/
namespace DSA.Project
open Finset
open scoped Classical
noncomputable section

abbrev Seg := ℚ × ℚ

def inside (I : Seg) (x : ℚ) := I.1 < x ∧ x < I.2
def covers (I : Seg) (x : ℚ) := I.1 ≤ x ∧ x < I.2
def depth (F : Finset Seg) (x : ℚ) := (F.filter fun I => covers I x).card
def width (I : Seg) := I.2-I.1
def endpoints (F : Finset Seg) := F.image Prod.fst ∪ F.image Prod.snd
def arc (I J : Seg) := inside J I.1 ∨ inside J I.2

def Valid (F : Finset Seg) (L U : ℚ) (q : ℕ) :=
  (∀ I ∈ F, L ≤ I.1 ∧ I.1 < I.2 ∧ I.2 ≤ U) ∧ ∀ x, depth F x ≤ q

structure Protected (F S A B : Finset Seg) (L U : ℚ) (q r : ℕ) (b : ℚ) : Prop where
  fixed : A ⊆ F
  loss : B ⊆ F
  disjoint : Disjoint A B
  starts : S ⊆ A
  cost : ∑ I ∈ B, width I ≤ b*(U-L)
  safe : ∀ I ∈ A, ∀ J ∈ F \ (A ∪ B), ¬arc I J
  count : A.card ≤ S.card*(4*q*(2*r+1))^q
  shallow : ∀ (T : Finset Seg) (j : ℕ), 0<j →
    (∀ I ∈ T, I.1 < I.2 ∧ I.1 ∈ endpoints A ∧ 0 < depth A I.1 ∧ depth A I.1 ≤ j) →
    Set.InjOn Prod.fst (T : Set Seg) → T.card ≤ 1+2*S.card*(4*q*(2*r+1))^(j+1)

theorem Valid.subset {F G : Finset Seg} {L U : ℚ} {q : ℕ}
    (h : Valid F L U q) (hs : G ⊆ F) : Valid G L U q :=
  ⟨fun I hi => h.1 I (hs hi),fun x => (card_le_card (filter_subset_filter _ hs)).trans (h.2 x)⟩

end
end DSA.Project
