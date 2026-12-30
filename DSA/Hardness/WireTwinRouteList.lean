/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WirePlan
public import DSA.Hardness.Routing
import Mathlib.Data.List.Nodup
import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-!
# Canonical routing by stable ranks

A label consists of the value reported by the copy and its class.
Within a fixed label we pair copies in order of increasing index.
An arbitrary label-preserving permutation is used only to establish
equality of the two list lengths.
-/

namespace DSA.Hardness.Wire.TwinRoute
open Finset

abbrev Tag := ℕ × Bool

def group (n : ℕ) (u : ℕ → Tag) (a : Tag) :=
  (List.range n).filter fun j => decide (u j = a)

def back (n : ℕ) (s t : ℕ → Tag) (x : ℕ) :=
  (group n s (t x)).getD ((group n t (t x)).idxOf x) 0

variable {n : ℕ} {s t : ℕ → Tag}

theorem group_length (e : Equiv.Perm (Fin n)) (h : ∀ i, t (e i).val = s i.val)
    (a : Tag) : (group n s a).length = (group n t a).length := by
  have num : List.range n = List.ofFn (@Fin.val n) := by
    refine List.ext_getElem (by simp) ?_
    intro i hi hj
    rw [List.getElem_range,List.getElem_ofFn]
  simp only [group,← List.countP_eq_length_filter,num,List.countP_ofFn,decide_eq_true_eq]
  rw [card_eq_sum_ones,card_eq_sum_ones,sum_filter,sum_filter]
  exact Fintype.sum_equiv e _ _ fun i => by simp only [h]

private theorem back_spec
    (len : ∀ a, (group n s a).length = (group n t a).length)
    {x : ℕ} (hx : x < n) :
    back n s t x < n ∧ s (back n s t x) = t x ∧ back n t s (back n s t x) = x := by
  have mem : x ∈ group n t (t x) := List.mem_filter.mpr
    ⟨List.mem_range.mpr hx,decide_eq_true rfl⟩
  let k := (group n t (t x)).idxOf x
  have lt : k < (group n t (t x)).length := List.idxOf_lt_length_of_mem mem
  have lt' : k < (group n s (t x)).length := (len _).symm ▸ lt
  have eq : back n s t x = (group n s (t x)).get ⟨k,lt'⟩ := by
    rw [back,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem lt',Option.getD_some]
    rfl
  have hs : back n s t x ∈ group n s (t x) := eq.symm ▸ List.get_mem _ _
  obtain ⟨inRange,lab⟩ := List.mem_filter.mp hs
  have label : s (back n s t x) = t x := of_decide_eq_true lab
  refine ⟨List.mem_range.mp inRange,label,?_⟩
  have no : (group n s (t x)).Nodup := (List.nodup_range).filter _
  have rank : (group n s (t x)).idxOf (back n s t x) = k := by
    rw [eq]
    exact List.get_idxOf no ⟨k,lt'⟩
  change (group n t (s (back n s t x))).getD
    ((group n s (s (back n s t x))).idxOf (back n s t x)) 0 = x
  rw [label,rank,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem lt,Option.getD_some]
  exact List.getElem_idxOf lt

theorem canonical {I : Type} (number : I ≃ Fin n) (p : Equiv.Perm I)
    (h : ∀ i, t (number (p i)).val = s (number i).val) :
    ∃ e : Equiv.Perm I, (∀ i, t (number (e i)).val = s (number i).val) ∧
      ∀ i, back n s t (number i).val = (number (e.symm i)).val := by
  have len := group_length (s := s) (t := t) ((number.symm.trans p).trans number)
    (fun i => by simpa only [Equiv.trans_apply,Equiv.apply_symm_apply] using h (number.symm i))
  have rev := fun a => (len a).symm
  let e : Equiv.Perm (Fin n) := {
    toFun i := ⟨back n t s i.val,(back_spec rev i.isLt).1⟩
    invFun i := ⟨back n s t i.val,(back_spec len i.isLt).1⟩
    left_inv i := Fin.ext (back_spec rev i.isLt).2.2
    right_inv i := Fin.ext (back_spec len i.isLt).2.2 }
  refine ⟨(number.trans e).trans number.symm,?_,?_⟩
  · intro i
    rw [Equiv.trans_apply,Equiv.apply_symm_apply]
    exact (back_spec rev (number i).isLt).2.1
  · intro i
    change _ = (number (number.symm (e.symm (number i)))).val
    rw [Equiv.apply_symm_apply]
    rfl

end DSA.Hardness.Wire.TwinRoute
