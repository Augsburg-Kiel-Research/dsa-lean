/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Distinguished

@[expose] public section

/-!
# Finding the distinguished coordinate by cumulative counts

The first q positions are the reserved copies in order. For the residual
list the cumulative count at y drops by exactly y+1. Counting how many
of these thresholds have been reached gives the value at position x.
-/

namespace DSA.Hardness.Wire
open Finset

def tally (m : ℕ) (u : ℕ → ℕ) (y : ℕ) :=
  ((List.range m).filter (fun j => decide (u j ≤ y))).length

def marker (m q : ℕ) (u : ℕ → ℕ) (x : ℕ) :=
  if x < q then x else
    ((List.range q).filter (fun y => decide (tally m u y + q ≤ x + (y+1)))).length

private theorem filtered (n : ℕ) (p : ℕ → Bool) :
    ((List.range n).filter p).length = (univ.filter (fun i : Fin n => p i.val)).card := by
  have eq : List.range n = List.ofFn (@Fin.val n) := by
    refine List.ext_getElem (by simp) ?_
    intro i hi hj
    rw [List.getElem_range,List.getElem_ofFn]
  rw [← List.countP_eq_length_filter,eq,List.countP_ofFn]

variable {m q : ℕ}

private theorem threshold (w : Fin m → Fin q)
    (base : ∀ i, i.val < q → (w i).val = i.val)
    (ord : ∀ i j, q ≤ i.val → i ≤ j → w i ≤ w j)
    (x : Fin m) (hx : q ≤ x.val) (y : Fin q) :
    (univ.filter (fun i => (w i).val ≤ y.val)).card + q ≤ x.val + (y.val + 1) ↔
      y.val < (w x).val := by
  let T (k : ℕ) := univ.filter (fun i : Fin m => i.val < k)
  let J (k : ℕ) := T k \ T q
  let U := univ.filter (fun i => (w i).val ≤ y.val)
  have size (k : ℕ) (h : k ≤ m) : (T k).card = k :=
    Fin.card_filter_val_lt.trans (min_eq_right h)
  have residual (k : ℕ) (l : q ≤ k) (h : k ≤ m) : (J k).card = k - q := by
    have sub : T q ⊆ T k := by
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hi).2 l⟩
    rw [show J k = T k \ T q from rfl,card_sdiff_of_subset sub,size k h,size q (l.trans h)]
  have first := size (y.val+1) (by omega)
  constructor
  · intro test
    by_contra! contra
    have sub : T (y.val+1) ∪ J (x.val+1) ⊆ U := by
      intro i
      simp only [U,T,J,mem_filter,mem_union,mem_sdiff,mem_univ,true_and]
      rintro (hi | ⟨le,lo⟩)
      · rw [base i (by omega)]
        omega
      · exact le_trans (ord i x (by omega) (by omega)) contra
    have dis : Disjoint (T (y.val+1)) (J (x.val+1)) := by
      rw [disjoint_left]
      intro i
      simp only [T,J,mem_filter,mem_sdiff,mem_univ,true_and]
      omega
    have card := card_le_card sub
    rw [card_union_of_disjoint dis,first,residual _ (by omega) (by omega)] at card
    change U.card + q ≤ _ at test
    omega
  · intro test
    have sub : U ⊆ T (y.val+1) ∪ J x.val := by
      intro i
      simp only [U,T,J,mem_filter,mem_union,mem_sdiff,mem_univ,true_and]
      intro hi
      by_cases small : i.val < q
      · rw [base i small] at hi
        exact .inl (by omega)
      · refine .inr ⟨?_,small⟩
        by_contra! contra
        have le : (w x).val ≤ (w i).val := ord x i hx contra
        omega
    have card := (card_le_card sub).trans (card_union_le _ _)
    rw [first,residual _ hx (by omega)] at card
    change U.card + q ≤ _
    omega

theorem marker_eq (v : Fin m → Fin q) (surj : Function.Surjective v)
    (u : ℕ → ℕ) (agree : ∀ i : Fin m, u i.val = (v i).val) (x : Fin m) :
    marker m q u x.val = (distinguishedRanks v surj x).val := by
  obtain ⟨base,_,ord⟩ := distinguished_spec v surj
  unfold marker
  split
  · exact (base x ‹_›).symm
  have hx : q ≤ x.val := by omega
  rw [filtered]
  let w := distinguishedRanks v surj
  refine Eq.trans ?_ (Fin.card_filter_val_lt.trans (min_eq_right (w x).isLt.le))
  congr 1
  apply filter_congr
  intro y _
  have cnt := distinguishedRanks_filter v surj (fun z => decide (z.val ≤ y.val))
  simp only [decide_eq_true_eq] at cnt
  simp only [tally,filtered,decide_eq_true_eq,agree,← cnt]
  exact threshold w base ord x hx y

end DSA.Hardness.Wire
