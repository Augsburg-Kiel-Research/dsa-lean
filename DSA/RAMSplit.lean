/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.RAMEndpoint
public import Mathlib.Data.List.Pairwise
public import Mathlib.Data.List.Perm.Basic

@[expose] public section

/-!
# Alternating subsequences of a sorted input

Every lower level set has at most one more occurrence in the first
subsequence than in the second. Equal keys are allowed.
-/
namespace DSA.RAM.Network

variable {α : Type} (v : α → ℚ)

def ordered (xs : List α) := xs.Pairwise fun i j => v i ≤ v j
def below (t : ℚ) (xs : List α) := (xs.filter fun x => decide (v x < t)).length

def split : List α → List α × List α
  | [] => ([],[])
  | x :: xs => let p := split xs; (x :: p.2,p.1)

theorem split_perm (xs : List α) : ((split xs).1 ++ (split xs).2).Perm xs := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    simp only [split,List.cons_append]
    exact (List.perm_append_comm.trans ih).cons _

theorem lengths (xs : List α) : (split xs).2.length ≤ (split xs).1.length ∧
    (split xs).1.length ≤ (split xs).2.length+1 ∧
    (split xs).1.length + (split xs).2.length = xs.length := by
  induction xs with
  | nil => simp [split]
  | cons _ xs ih => simp only [split,List.length_cons]; omega

theorem split_half {xs : List α} {n : ℕ} (h : xs.length ≤ 2^(n+1)) :
    (split xs).1.length ≤ 2^n ∧ (split xs).2.length ≤ 2^n := by
  have := lengths xs
  rw [pow_succ] at h
  omega

variable {v} {xs ys : List α} {x : α}

theorem cons_order : ordered v (x::xs) ↔ (∀ y ∈ xs, v x ≤ v y) ∧ ordered v xs :=
  List.pairwise_cons

theorem split_order (h : ordered v xs) : ordered v (split xs).1 ∧ ordered v (split xs).2 := by
  induction xs with
  | nil => simp [split,ordered]
  | cons x xs ih =>
    obtain ⟨hl,hr⟩ := cons_order.mp h
    obtain ⟨ha,hb⟩ := ih hr
    exact ⟨cons_order.mpr ⟨fun y hy => hl y ((split_perm xs).mem_iff.mp
      (List.mem_append_right _ hy)),hb⟩,ha⟩

theorem none_below {t : ℚ} (h : ∀ i ∈ xs, t ≤ v i) : below v t xs = 0 := by
  apply List.length_eq_zero_iff.mpr
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro i hi
  obtain ⟨hi,hlt⟩ := List.mem_filter.mp hi
  exact (not_lt.mpr (h i hi)) (of_decide_eq_true hlt)

theorem positive_below {t : ℚ} {i : α} (hi : i ∈ xs) (hl : v i < t) :
    0 < below v t xs :=
  List.length_pos_of_mem (List.mem_filter.mpr ⟨hi,decide_eq_true hl⟩)

theorem count_cons (x : α) (t : ℚ) (xs : List α) :
    below v t (x::xs) = below v t xs + if v x < t then 1 else 0 := by
  by_cases h : v x < t <;> simp [below,h]

theorem count_perm (t : ℚ) (h : xs.Perm ys) : below v t xs = below v t ys :=
  (h.filter _).length_eq

theorem count_append (t : ℚ) (xs ys : List α) :
    below v t (xs++ys) = below v t xs + below v t ys := by simp [below]

theorem split_count (h : ordered v xs) (t : ℚ) :
    below v t (split xs).2 ≤ below v t (split xs).1 ∧
      below v t (split xs).1 ≤ below v t (split xs).2+1 := by
  induction xs with
  | nil => simp [split]
  | cons x xs ih =>
    obtain ⟨hl,hr⟩ := cons_order.mp h
    have hh := ih hr
    simp only [split,count_cons]
    split
    · omega
    · rename_i hn
      have he := none_below (v := v) (xs := xs) (t := t)
        (fun i hi => (not_lt.mp hn).trans (hl i hi))
      have ht := count_perm (v := v) t (split_perm xs)
      rw [count_append] at ht
      omega

end DSA.RAM.Network
