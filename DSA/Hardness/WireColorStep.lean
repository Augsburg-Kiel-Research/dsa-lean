/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireQuery
import Mathlib.Data.List.OfFn
import Mathlib.Data.Finset.Card

@[expose] public section

/-!
# Coloring indexed intervals in arbitrary input order

Earlier arrivals take precedence, with ties broken by list index.
Each pass updates all colors simultaneously from the preceding pass.
After as many passes as requests, the list is stable. This realizes
the greedy coloring without a sorting or an inverse permutation step.
-/

namespace DSA.Hardness.Wire
open Finset

namespace Color

def start (s : List Job) (i : ℕ) := (s.getD i (0,0,0)).1

def stop (s : List Job) (i : ℕ) := (s.getD i (0,0,0)).2.1

def earlier (s : List Job) (i j : ℕ) : Bool :=
  decide (start s i < start s j ∨ start s i = start s j ∧ i < j)

def before (s : List Job) (i j : ℕ) : Bool :=
  earlier s j i && decide (start s i < stop s j)

def blocked (s : List Job) (c : List ℕ) (i : ℕ) : List ℕ :=
  ((List.range s.length).filter (before s i)).map fun j => c.getD j 0

def fresh (R : ℕ) (u : List ℕ) : ℕ :=
  (List.range R).findIdx fun k => decide (u.count k = 0)

def step (R : ℕ) (s : List Job) (c : List ℕ) : List ℕ :=
  (List.range s.length).map fun i => fresh R (blocked s c i)

variable {s : List Job} {i j R : ℕ}

theorem fresh_le (R : ℕ) (u : List ℕ) : fresh R u ≤ R := by
  simpa only [fresh,List.length_range] using List.findIdx_le_length
    (xs := List.range R) (p := fun k => decide (u.count k = 0))

theorem fresh_spec {u : List ℕ} (h : u.length < R) : fresh R u < R ∧ fresh R u ∉ u := by
  have good : ∃ k ∈ List.range R, decide (u.count k = 0) = true := by
    by_contra! no
    have sub : range R ⊆ u.toFinset := by
      intro k hk
      have hk' : k ∈ List.range R := List.mem_range.mpr (mem_range.mp hk)
      simpa [List.count_eq_zero] using no k hk'
    have size := (card_le_card sub).trans (List.toFinset_card_le u)
    rw [card_range] at size
    omega
  have small := List.findIdx_lt_length_of_exists good
  have free := List.findIdx_getElem (w := small)
  rw [List.getElem_range,decide_eq_true_eq,List.count_eq_zero] at free
  rw [List.length_range] at small
  exact ⟨small,free⟩

@[simp] theorem length_step (R : ℕ) (s : List Job) (c : List ℕ) :
    (step R s c).length = s.length := by simp [step]

theorem get_step (R : ℕ) (c : List ℕ) (hi : i < s.length) :
    (step R s c).getD i 0 = fresh R (blocked s c i) := by
  have h : i < (step R s c).length := by simpa using hi
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some]
  simp only [step,List.getElem_map,List.getElem_range]

def predecessors (s : List Job) (i : ℕ) :=
  (range s.length).filter (fun j => earlier s j i)

theorem rank_lt (hi : i < s.length) : (predecessors s i).card < s.length := by
  apply lt_of_lt_of_eq _ (card_range s.length)
  apply card_lt_card
  refine ⟨filter_subset _ _,fun h => ?_⟩
  have := h (mem_range.mpr hi)
  simp [predecessors,earlier] at this

theorem rank_strict (hj : j < s.length) (h : earlier s j i) :
    (predecessors s j).card < (predecessors s i).card := by
  apply card_lt_card
  refine ⟨?_,fun sub => ?_⟩
  · intro k hk
    obtain ⟨hk,lt⟩ := mem_filter.mp hk
    refine mem_filter.mpr ⟨hk,?_⟩
    simp only [earlier,decide_eq_true_eq] at lt h ⊢
    omega
  · have := sub (mem_filter.mpr ⟨mem_range.mpr hj,h⟩ : j ∈ predecessors s i)
    simp [predecessors,earlier] at this

theorem stable (R : ℕ) (n : ℕ) (hi : i < s.length) (hn : (predecessors s i).card < n) :
    ((step R s)^[n+1] []).getD i 0 = ((step R s)^[n] []).getD i 0 := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [Function.iterate_succ_apply',get_step _ _ hi,
      Function.iterate_succ_apply',get_step _ _ hi]
    apply congrArg (fresh R)
    unfold blocked
    apply List.map_congr_left
    intro j hj
    obtain ⟨mem,lt⟩ := List.mem_filter.mp hj
    have h := List.mem_range.mp mem
    have small := rank_strict h (Bool.and_eq_true_iff.mp lt).1
    rw [← Function.iterate_succ_apply' (step R s)]
    exact ih h (by omega)

end Color

def colors (R : ℕ) (s : List Job) := (Color.step R s)^[s.length] []

theorem colors_length (R : ℕ) (s : List Job) : (colors R s).length = s.length := by
  unfold colors
  cases h : s.length with
  | zero => rfl
  | succ n => rw [Function.iterate_succ_apply',Color.length_step,h]

end DSA.Hardness.Wire
