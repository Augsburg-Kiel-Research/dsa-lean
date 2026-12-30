/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.RAMSort
public import Mathlib.Algebra.BigOperators.Group.List.Basic

@[expose] public section

/-!
# Input traffic of the sorting network

Charge both sides of each comparison. The bound is valid for any
nonnegative integer weight on a label and hence for variable length
rational records.
-/
namespace DSA.RAM.Network
variable {α : Type} (v : α → ℚ) (w : α → ℕ)

def mass (xs : List α) := (xs.map w).sum

theorem mass_append (xs ys : List α) :
    mass w (xs++ys) = mass w xs + mass w ys := by simp [mass]

theorem mass_split (xs : List α) :
    mass w (split xs).1 + mass w (split xs).2 = mass w xs := by
  rw [← mass_append]
  exact ((split_perm xs).map w).sum_eq

theorem mass_merge (k : ℕ) (xs ys : List α) :
    mass w (merge v k xs ys) = mass w xs + mass w ys := by
  rw [← mass_append]
  exact ((merge_perm v k xs ys).map w).sum_eq

def checks : List α → List α → List (α × α)
  | [],_ => []
  | _::_,[] => []
  | x::xs,y::ys => (x,y) :: checks xs ys

def mergeTrace : ℕ → List α → List α → List (α × α)
  | 0,xs,ys => checks xs ys
  | k+1,xs,ys =>
    let a := (split xs).1
    let b := (split ys).1
    let c := (split xs).2
    let d := (split ys).2
    mergeTrace k a b ++ mergeTrace k c d ++ checks (merge v k a b).tail (merge v k c d)

def sortTrace : ℕ → List α → List (α × α)
  | 0,_ => []
  | k+1,xs =>
    let a := (split xs).1
    let b := (split xs).2
    sortTrace k a ++ sortTrace k b ++ mergeTrace v k (sort v k a) (sort v k b)

def pair (r : α × α) := w r.1 + w r.2

theorem checks_le (xs ys : List α) :
    mass (pair w) (checks xs ys) ≤ mass w xs + mass w ys := by
  induction xs generalizing ys with
  | nil => simp [checks,mass]
  | cons x xs ih =>
    cases ys with
    | nil => simp [checks,mass]
    | cons y ys =>
      have hh := ih ys
      simp only [checks,mass,List.map_cons,List.sum_cons,pair] at *
      omega

theorem tail_le (xs : List α) : mass w xs.tail ≤ mass w xs := by
  cases xs <;> simp [mass]

theorem merge_traffic (k : ℕ) (xs ys : List α) :
    mass (pair w) (mergeTrace v k xs ys) ≤ (k+1)*(mass w xs+mass w ys) := by
  induction k generalizing xs ys with
  | zero => simpa [mergeTrace] using checks_le w xs ys
  | succ k ih =>
    simp only [mergeTrace,mass_append]
    apply (Nat.add_le_add (Nat.add_le_add (ih _ _) (ih _ _)) ((checks_le w _ _).trans
      (Nat.add_le_add_right (tail_le w _) _))).trans
    rw [mass_merge,mass_merge,← Nat.mul_add,Nat.succ_mul (k+1)]
    have he : mass w (split xs).1+mass w (split ys).1+
        (mass w (split xs).2+mass w (split ys).2) = mass w xs+mass w ys := by
      have := mass_split w xs
      have := mass_split w ys
      omega
    rw [he]

theorem traffic (k : ℕ) (xs : List α) :
    mass (pair w) (sortTrace v k xs) ≤ k^2*mass w xs := by
  induction k generalizing xs with
  | zero => simp [sortTrace,mass]
  | succ k ih =>
    simp only [sortTrace,mass_append]
    apply (Nat.add_le_add (Nat.add_le_add (ih _) (ih _)) (merge_traffic _ _ _ _ _)).trans
    have hh (ys : List α) : mass w (sort v k ys) = mass w ys :=
      ((sort_perm _ _ _).map w).sum_eq
    rw [hh,hh,← Nat.mul_add,mass_split,← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by nlinarith)

end DSA.RAM.Network
