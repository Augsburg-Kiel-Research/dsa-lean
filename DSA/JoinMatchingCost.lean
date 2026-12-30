/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinMatchings

@[expose] public section

/-!
# Partly occupied shared rows

The inner cost measures disagreements inside the pairs. The
outer cost measures disagreements between consecutive pairs
with a specified left neighbor and an absent right neighbor.
Splicing two pairs into one matching edge increases outer
cost by precisely the disagreement of the two new vertices.
-/

namespace DSA.Join.Matchings
open scoped Classical

variable {α : Type} {P Q : Pairs α} {a b c d : α} {t : α → Bool}

def diff (a b : Bool) : ℕ := if a = b then 0 else 1

theorem diff_le (a b) : diff a b ≤ 1 := by unfold diff; split <;> decide
theorem diff_symm (a b) : diff a b = diff b a := by simp [diff,eq_comm]

def inner (t : α → Bool) := weight (fun x y => diff (t x) (t y))

def outer (t : α → Bool) : Pairs α → Bool → ℕ
  | [],p => diff p false
  | (x,y)::P,p => diff p (t x) + outer t P (t y)

def Ascending (t : α → Bool) (xs : List α) :=
  xs.Pairwise (fun i j => t i = true → t j = true)

theorem Same.inner_eq (h : Same P Q) (t : α → Bool) : inner t P = inner t Q :=
  h _ (fun _ _ => diff_symm _ _)

theorem inner_full (h : ∀ i ∈ vertices P, t i = true) : inner t P = 0 := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    obtain ⟨x,y⟩ := p
    have hh := ih (fun i hi => h i (by simp [hi]))
    change diff (t x) (t y) + inner t P = 0
    simp [hh,h x (by simp),h y (by simp),diff]

theorem outer_full (h : ∀ i ∈ vertices P, t i = true) (p : Bool) :
    outer t P p ≤ diff p true + 1 := by
  induction P generalizing p with
  | nil => exact (diff_le p false).trans (Nat.le_add_left _ _)
  | cons u P ih =>
    obtain ⟨x,y⟩ := u
    have hh := ih (fun i hi => h i (by simp [hi])) true
    simp [outer,h x (by simp),h y (by simp)]
    simpa [diff] using hh

theorem ascending_tail (h : Ascending t (vertices ((a,b)::P))) : Ascending t (vertices P) :=
  (List.pairwise_cons.mp (List.pairwise_cons.mp h).2).2

theorem ascending_all (h : Ascending t (vertices ((a,b)::P)))
    (ha : t a = true ∨ t b = true) : ∀ i ∈ vertices P, t i = true := by
  intro i hi
  rcases ha with ha|ha
  · exact (List.pairwise_cons.mp h).1 i (List.mem_cons_of_mem _ hi) ha
  · exact (List.pairwise_cons.mp (List.pairwise_cons.mp h).2).1 i hi ha

theorem inner_one (h : Ascending t (vertices P)) : inner t P ≤ 1 := by
  induction P with
  | nil => exact Nat.zero_le _
  | cons p P ih =>
    obtain ⟨a,b⟩ := p
    unfold inner
    rw [weight_cons]
    by_cases he : t a = true ∨ t b = true
    · have hh := inner_full (ascending_all h he)
      unfold inner at hh
      rw [hh,add_zero]
      exact diff_le _ _
    · have hh := ih (ascending_tail h)
      have hd : diff (t a) (t b) = 0 := by simp_all [diff]
      rw [hd,zero_add]
      exact hh

def Fits (B P : Pairs α) :=
  (vertices P).Perm (vertices B) ∧
  ∀ t, Ascending t (vertices B) → outer t P false ≤ 3

theorem Fits.prepend (h : Fits Q P) (a b : α) : Fits ((a,b)::Q) ((a,b)::P) := by
  refine ⟨List.Perm.cons _ (List.Perm.cons _ h.1),fun t ht => ?_⟩
  rw [outer]
  by_cases he : t a = true ∨ t b = true
  · have hh := outer_full (P := P) (t := t)
      (fun i hi => ascending_all ht he i (h.1.mem_iff.mp hi)) (t b)
    have := diff_le (t b) true
    have := diff_le false (t a)
    omega
  · have hh := h.2 t (ascending_tail ht)
    simp only [not_or,Bool.not_eq_true] at he
    simpa [he.1,he.2,diff] using hh

theorem outer_splice (U V : Pairs α) (a b c d : α) (p : Bool) (t : α → Bool) :
    outer t (U++(c,a)::(b,d)::V) p = outer t (U++(c,d)::V) p + diff (t a) (t b) := by
  induction U generalizing p with
  | nil => simp [outer]; omega
  | cons q U ih =>
    obtain ⟨x,y⟩ := q
    simp only [List.cons_append,outer,ih]
    omega

theorem Fits.insert {U V : Pairs α} (h : Fits Q (U++(c,d)::V)) {a b x y : α}
    (heq : ∀ t : α → Bool, diff (t x) (t y) = diff (t a) (t b))
    (hs : (vertices (U++(c,x)::(y,d)::V)).Perm (vertices ((a,b)::Q))) :
    Fits ((a,b)::Q) (U++(c,x)::(y,d)::V) := by
  refine ⟨hs,fun t ht => ?_⟩
  rw [outer_splice,heq t]
  by_cases he : t a = true ∨ t b = true
  · have hh := outer_full (P := U++(c,d)::V) (t := t)
      (fun i hi => ascending_all ht he i (h.1.mem_iff.mp hi)) false
    have := diff_le false true
    have := diff_le (t a) (t b)
    omega
  · have hd : diff (t a) (t b) = 0 := by simp_all [diff]
    rw [hd,add_zero]
    exact h.2 _ (ascending_tail ht)

end DSA.Join.Matchings
