/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.List.Count
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.List.Sort

@[expose] public section

/-!
# One distinguished position for each value

Remove one copy of each coordinate value, sort the remaining copies,
then prepend the values in order. Surjectivity ensures that each removal
succeeds. The resulting list has the same multiplicities as the input.
-/

namespace DSA.Hardness

open Finset

variable {m q : ℕ} (v : Fin m → Fin q)

abbrev distinguishedList : List (Fin q) :=
  List.finRange q ++ ((List.ofFn v).diff (List.finRange q)).mergeSort (· ≤ ·)

theorem distinguishedList_perm (hv : Function.Surjective v) :
    (distinguishedList v).Perm (List.ofFn v) := by
  have sub : (List.finRange q).Subperm (List.ofFn v) :=
    (List.nodup_finRange q).subperm (fun x _ => List.mem_ofFn.mpr (hv x))
  exact ((List.mergeSort_perm _ _).append_left _).trans
    (List.subperm_append_diff_self_of_count_le (List.subperm_ext_iff.mp sub))

theorem distinguishedList_length (hv : Function.Surjective v) :
    (distinguishedList v).length = m :=
  (distinguishedList_perm v hv).length_eq.trans List.length_ofFn

/-- The coordinate list indexed by the same rank type as the triples. -/
def distinguishedRanks (hv : Function.Surjective v) (i : Fin m) : Fin q :=
  (distinguishedList v)[i.val]'(by rw [distinguishedList_length v hv]; exact i.isLt)

theorem distinguishedRanks_perm (hv : Function.Surjective v) :
    (List.ofFn (distinguishedRanks v hv)).Perm (List.ofFn v) := by
  have e : List.ofFn (distinguishedRanks v hv) = distinguishedList v := by
    refine List.ext_getElem (by rw [List.length_ofFn, distinguishedList_length v hv]) ?_
    intro i hi _
    rw [List.getElem_ofFn]
    rfl
  rw [e]
  exact distinguishedList_perm v hv

/-- In particular, every bit test sees the same number of ones. -/
theorem distinguishedRanks_filter (hv : Function.Surjective v) (p : Fin q → Bool) :
    (univ.filter (fun i => p (distinguishedRanks v hv i))).card =
      (univ.filter (fun i => p (v i))).card := by
  rw [← List.countP_ofFn, ← List.countP_ofFn]
  exact (distinguishedRanks_perm v hv).countP_eq p

private theorem sorted_le_get {l : List (Fin q)} (hs : l.SortedLE)
    {i j : ℕ} {hi : i < l.length} {hj : j < l.length} (h : i ≤ j) :
    l[i] ≤ l[j] :=
  hs.monotone_get (show (⟨i,hi⟩ : Fin l.length) ≤ ⟨j,hj⟩ from h)

theorem distinguished_spec (hv : Function.Surjective v) :
    let w := distinguishedRanks v hv
    (∀ i : Fin m, i.val < q → (w i).val = i.val) ∧
      (∀ x, (univ.filter (fun i => w i = x)).card =
        (univ.filter (fun i => v i = x)).card) ∧
      ∀ i j : Fin m, q ≤ i.val → i ≤ j → w i ≤ w j := by
  intro w
  unfold w
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have h : i.val < (List.finRange q).length := by simpa using hi
    unfold distinguishedRanks distinguishedList
    rw [List.getElem_append_left h, List.getElem_finRange]
    rfl
  · intro x
    rw [← List.count_ofFn, ← List.count_ofFn]
    exact (distinguishedRanks_perm v hv).count_eq x
  · intro i j hi hij
    have h : (List.finRange q).length ≤ i.val := by simpa using hi
    have h' : (List.finRange q).length ≤ j.val := h.trans hij
    unfold distinguishedRanks distinguishedList
    rw [List.getElem_append_right h, List.getElem_append_right h']
    exact sorted_le_get List.sortedLE_mergeSort (Nat.sub_le_sub_right hij _)

theorem distinguished (hv : Function.Surjective v) :
    ∃ w : Fin m → Fin q, (∀ i : Fin m, i.val < q → (w i).val = i.val) ∧
      (∀ x, (univ.filter (fun i => w i = x)).card =
        (univ.filter (fun i => v i = x)).card) ∧
      ∀ i j : Fin m, q ≤ i.val → i ≤ j → w i ≤ w j := by
  exact ⟨distinguishedRanks v hv, distinguished_spec v hv⟩

end DSA.Hardness
