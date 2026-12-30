/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireColorStep
import Mathlib.Data.Fintype.Fin

@[expose] public section

namespace DSA.Hardness.Wire
open Finset

namespace Color

variable {s : List Job} {R : ℕ}

theorem start_get (i : Fin s.length) : start s i.val = (s.get i).1 := by
  rw [start,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem i.isLt,Option.getD_some]
  rfl

theorem stop_get (i : Fin s.length) : stop s i.val = (s.get i).2.1 := by
  rw [stop,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem i.isLt,Option.getD_some]
  rfl

private theorem indices (n : ℕ) (p : ℕ → Bool) :
    ((List.range n).filter p).length = (univ.filter (fun i : Fin n => p i.val)).card := by
  have eq : List.range n = List.ofFn (@Fin.val n) := by
    refine List.ext_getElem (by simp) ?_
    intro i hi hj
    rw [List.getElem_range,List.getElem_ofFn]
  rw [← List.countP_eq_length_filter,eq,List.countP_ofFn]

private theorem occurrences (s : List Job) (p : Job → Bool) :
    (s.filter p).length = (univ.filter (fun i => p (s.get i))).card := by
  have eq : List.ofFn s.get = s := List.ofFn_getElem
  rw [← List.countP_eq_length_filter,← List.countP_ofFn,eq]

theorem blocked_small (c : List ℕ) (i : Fin s.length) (hi : (s.get i).1 < (s.get i).2.1)
    (cap : ∀ t : ℕ, (s.filter (fun j => decide (j.1 ≤ t ∧ t < j.2.1))).length ≤ R) :
    (blocked s c i.val).length < R := by
  apply lt_of_lt_of_le _ (cap (s.get i).1)
  rw [blocked,List.length_map,indices,occurrences]
  apply card_lt_card
  refine ⟨?_,fun sub => ?_⟩
  · intro j hj
    simp only [mem_filter,mem_univ,true_and,before,earlier,Bool.and_eq_true_iff,
      decide_eq_true_eq,start_get,stop_get] at hj ⊢
    omega
  · have mem := sub (x := i) (mem_filter.mpr ⟨mem_univ _,decide_eq_true ⟨le_rfl,hi⟩⟩)
    simp [before,earlier] at mem

theorem fixed (R : ℕ) (i : Fin s.length) :
    (colors R s).getD i.val 0 = fresh R (blocked s (colors R s) i.val) := by
  have eq := stable R s.length i.isLt (rank_lt i.isLt)
  rw [Function.iterate_succ_apply',get_step _ _ i.isLt] at eq
  exact eq.symm

end Color

open Color

theorem colors_correct_of_valid {R : ℕ} {s : List Job}
    (valid : ∀ i : Fin s.length, (s.get i).1 < (s.get i).2.1)
    (cap : ∀ t : ℕ, (s.filter (fun j => decide (j.1 ≤ t ∧ t < j.2.1))).length ≤ R) :
    (∀ i : Fin s.length, (colors R s).getD i.val 0 < R) ∧
    ∀ i j : Fin s.length, i ≠ j → (s.get i).1 < (s.get j).2.1 →
      (s.get j).1 < (s.get i).2.1 →
      (colors R s).getD i.val 0 ≠ (colors R s).getD j.val 0 := by
  have spec (i : Fin s.length) := fresh_spec (blocked_small (colors R s) i (valid i) cap)
  have diff (i j : Fin s.length) (h : before s i.val j.val) :
      (colors R s).getD i.val 0 ≠ (colors R s).getD j.val 0 := by
    rw [fixed R i]
    intro eq
    apply (spec i).2
    exact List.mem_map.mpr ⟨j.val,List.mem_filter.mpr ⟨List.mem_range.mpr j.isLt,h⟩,eq.symm⟩
  refine ⟨fun i => (fixed R i).trans_lt (spec i).1,?_⟩
  intro i j ne lt gt
  have cases : before s i.val j.val ∨ before s j.val i.val := by
    simp only [before,earlier,Bool.and_eq_true_iff,decide_eq_true_eq,start_get,stop_get]
    omega
  exact cases.elim (diff i j) (fun h => (diff j i h).symm)

theorem colors_correct {R : ℕ} {s : List Job} (hs : Proper s)
    (cap : ∀ t : ℕ, (s.filter (fun j => decide (j.1 ≤ t ∧ t < j.2.1))).length ≤ R) :
    (∀ i : Fin s.length, (colors R s).getD i.val 0 < R) ∧
    ∀ i j : Fin s.length, i ≠ j → (s.get i).1 < (s.get j).2.1 →
      (s.get j).1 < (s.get i).2.1 →
      (colors R s).getD i.val 0 ≠ (colors R s).getD j.val 0 :=
  colors_correct_of_valid (fun i => (hs i).1) cap

end DSA.Hardness.Wire
