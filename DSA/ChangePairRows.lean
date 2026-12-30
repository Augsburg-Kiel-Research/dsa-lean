/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ChangePairs

@[expose] public section

namespace DSA.Batch.Change.Intersections
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} {X : Instance ι} {A S : Finset ι} {x z : ℚ}
    {i j : ι} {xs : List Record} {q : ℕ}

def recOf (X : Instance ι) (S : Finset ι) (i : ι) : Record := (X.start i,X.stop i,bit S i)
def input (X : Instance ι) (A S : Finset ι) := A.toList.map (recOf X S)
def job (X : Instance ι) (e : ι × ι) : Machine.Row := (first X e,last X e,1)

theorem exposed (X : Instance ι) (S : Finset ι) (i j : ι) (x z : ℚ) :
    keep (x,z) (recOf X S i,recOf X S j) ↔
      Visible X x z i ∧ Visible X x z j ∧ X.Meet i j ∧ bit S i ≠ bit S j := by
  simp only [keep,visible,seen,recOf,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_eq_false_iff_ne]
  constructor
  · rintro ⟨⟨⟨hi,hj⟩,hm⟩,hd⟩
    exact ⟨hi.imp of_decide_eq_true of_decide_eq_true, hj.imp of_decide_eq_true of_decide_eq_true,
      of_decide_eq_true hm,hd⟩
  · rintro ⟨hi,hj,hm,hd⟩
    exact ⟨⟨⟨Or.imp decide_eq_true decide_eq_true hi,Or.imp decide_eq_true decide_eq_true hj⟩,
      decide_eq_true hm⟩,hd⟩

theorem mem_rows {a : Machine.Row} :
    a ∈ rowsAt (input X A S) (x,z) ↔ ∃ e ∈ edges X A S x z, job X e = a := by
  rw [rowsAt,List.mem_map]
  constructor
  · rintro ⟨⟨u,v⟩,he,ha⟩
    obtain ⟨hp,h⟩ := List.mem_filter.mp he
    obtain ⟨hu,hv⟩ := List.mem_product.mp hp
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hu
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
    rw [mem_toList] at hi hj
    obtain ⟨h₁,h₂,h₃⟩ := (exposed ..).mp h
    exact ⟨(i,j),mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨hi,h₁⟩,
      mem_filter.mpr ⟨hj,h₂⟩⟩,h₃⟩,ha⟩
  · rintro ⟨⟨i,j⟩,he,ha⟩
    obtain ⟨hv,hh⟩ := mem_filter.mp he
    obtain ⟨hi,hj⟩ := mem_product.mp hv
    obtain ⟨hi,h₁⟩ := mem_filter.mp hi
    obtain ⟨hj,h₂⟩ := mem_filter.mp hj
    exact ⟨(recOf X S i,recOf X S j),List.mem_filter.mpr ⟨List.mem_product.mpr
      ⟨List.mem_map.mpr ⟨i,mem_toList.mpr hi,rfl⟩,List.mem_map.mpr ⟨j,mem_toList.mpr hj,rfl⟩⟩,
      (exposed ..).mpr ⟨h₁,h₂,hh⟩⟩,ha⟩

theorem valid {e : ι × ι} (he : e ∈ edges X A S x z) : first X e < last X e := by
  have hm := (mem_filter.mp he).2.1
  exact max_lt (lt_min (X.valid _) hm.1) (lt_min hm.2 (X.valid _))

theorem fold_le (xs : List ℕ) (u v : ℕ) :
    xs.foldl max u ≤ v ↔ u ≤ v ∧ ∀ i ∈ xs, i ≤ v := by
  induction xs generalizing u with
  | nil => simp
  | cons i xs ih => simp [ih,max_le_iff,and_assoc]

theorem compute_le :
    compute xs ≤ q ↔ ∀ p ∈ times xs, value xs p ≤ q := by
  simp [compute,fold_le]

end
end DSA.Batch.Change.Intersections
