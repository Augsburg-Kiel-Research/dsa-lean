/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.OccurrenceCount
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
## Decoding copies by majority

A directed regular graph has equal flow across a cut in either
direction. Thus even when the false copies form the minority, the
number of true-to-false darts pays for changing every minority copy.
The proof also covers variables with no occurrences and ties.
-/

namespace DSA.Hardness.Triples.Occurrence
open Finset

section Majority

variable {X : Type} [Fintype X] {D : ℕ} (r : Equiv.Perm (X × Fin D)) (b : X → Bool)

def votes (b : X → Bool) (k : Bool) := univ.filter (fun i => b i = k)

def majority (b : X → Bool) := decide (Fintype.card X < 2*(votes b true).card)

def down := univ.filter (fun e : X × Fin D => b e.1 = true ∧ b (r e).1 = false)

private theorem balance :
    (univ.filter (fun e : X × Fin D => b e.1 = false ∧ b (r e).1 = true)).card =
      (down r b).card := by
  let f (e : X × Fin D) : ℕ := if b e.1 = true then 1 else 0
  have eq (e : X × Fin D) :
      f e + (if b e.1 = false ∧ b (r e).1 = true then 1 else 0) =
      f (r e) + (if b e.1 = true ∧ b (r e).1 = false then 1 else 0) := by
    unfold f
    cases b e.1 <;> cases b (r e).1 <;> decide
  have flow := sum_congr (s₁ := univ) rfl (fun e _ => eq e)
  rw [sum_add_distrib, sum_add_distrib, Equiv.sum_comp r f] at flow
  rw [down,card_filter,card_filter]
  exact Nat.add_left_cancel flow

theorem majority_cost [DecidableEq X]
    (expansion : ∀ S : Finset X, 2*S.card ≤ Fintype.card X →
      S.card ≤ (univ.filter (fun e : X × Fin D => e.1 ∈ S ∧ (r e).1 ∉ S)).card) :
    (univ.filter (fun i => b i ≠ majority b)).card ≤ (down r b).card := by
  by_cases small : 2*(votes b true).card ≤ Fintype.card X
  · have eq : majority b = false := decide_eq_false (not_lt.mpr small)
    rw [eq]
    simpa [votes,down] using expansion (votes b true) small
  · have eq : majority b = true := decide_eq_true (lt_of_not_ge small)
    have total : (votes b true).card + (votes b false).card = Fintype.card X := by
      simpa [votes] using card_filter_add_card_filter_not (s := univ) (fun i => b i = true)
    rw [eq,← balance]
    simpa [votes] using expansion (votes b false) (by omega)

end Majority

variable {M V D : ℕ} {F : Formula M V}

def mismatch (F : Formula M V) (b : Fin (M*3) → Bool) (a : Fin V → Bool) :=
  univ.filter (fun i : Occ M => b (point i) ≠ a (F.var i))

def localVotes (F : Formula M V) (b : Fin (M*3) → Bool) (x : Fin V) (i : Fiber F x) :=
  b (point i.val)

def decode (F : Formula M V) (b : Fin (M*3) → Bool) (x : Fin V) :=
  majority (localVotes F b x)

private theorem violated_subset (b : Fin (M*3) → Bool) (a : Fin V → Bool) :
    F.violated a ⊆ original F b ∪ (mismatch F b a).image Prod.fst := by
  intro c hc
  by_cases old : c ∈ original F b
  · exact mem_union_left _ old
  have h : ¬ ∀ j, b (point (c,j)) ≠ F.want (c,j) :=
    fun e => old (mem_filter.mpr ⟨mem_univ _,e⟩)
  obtain ⟨j,hj⟩ := not_forall.mp h
  have he := not_not.mp hj
  exact mem_union_right _ (mem_image.mpr ⟨(c,j),mem_filter.mpr
    ⟨mem_univ _,by rw [he]; exact Ne.symm ((mem_filter.mp hc).2 j)⟩,rfl⟩)

namespace Graph

variable (G : Graph F D) (b : Fin (M*3) → Bool)
include G

theorem repair_cost : (mismatch F b (decode F b)).card ≤ (G.broken b).card := by
  rw [mismatch,broken,card_filter,card_filter,
    ← Equiv.sum_comp (Equiv.sigmaFiberEquiv F.var),Fintype.sum_sigma,
    ← Equiv.sum_comp (flatten F D),Fintype.sum_sigma]
  refine sum_le_sum fun x _ => ?_
  have h := majority_cost (G.rot x) (localVotes F b x) (G.expansion x)
  rw [down,card_filter,card_filter] at h
  change (∑ i : Fiber F x, if b (point i.val) ≠ decode F b (F.var i.val) then 1 else 0) ≤
    ∑ e : Fiber F x × Fin D,
      if b (point e.1.val) = true ∧ b (point (G.wire (e.1.val,e.2)).1) = false then 1 else 0
  refine le_trans (le_of_eq ?_) (h.trans_eq ?_)
  · refine sum_congr rfl fun i _ => ?_
    have same : F.var i.val = x := i.property
    rw [same]
    rfl
  · refine sum_congr rfl fun e _ => ?_
    rw [G.wire_local]
    rfl

theorem decode_bound :
    (F.violated (decode F b)).card ≤ (G.copy.violated b).card := by
  rw [G.violated_eq]
  exact (card_le_card (violated_subset b _)).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_image_le.trans (G.repair_cost b)) _))

theorem recover : ∃ a, (F.violated a).card ≤ (G.copy.violated b).card :=
  ⟨_,G.decode_bound b⟩

end Graph
end DSA.Hardness.Triples.Occurrence
