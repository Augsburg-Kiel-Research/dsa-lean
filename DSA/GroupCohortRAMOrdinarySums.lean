/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupCohortRAM

@[expose] public section

namespace DSA.RAM.Grouping.Catalogue
open Exact Exact.Term
open scoped DSA.RAM.Block

/-! A group number and an original tag determine the input order.
The first two scans accumulate whole-group hulls and individual
bottom offsets. -/

def mass (X : Instance ι) (q : ι → ℕ) (xs : List ι) (k : ℕ) :=
  ((xs.filter fun i => decide (q i = k)).map X.height).sum

structure Data (ι : Type) (B : ℕ) where
  X : Instance ι
  tag : ι ↪ ℕ
  group : ι → ℕ
  xs : List ι
  n : ℕ
  k : ℕ
  s : ℕ
  w : ℕ
  h : ℕ
  H : ℚ
  time : 0 < w
  scale : 0 < s
  cap : 0 < H
  high : h ≤ B
  count : n ≤ B
  unit : s ≤ B
  low : H ≤ 1
  limit : xs.length ≤ n
  many : k ≤ n
  small : ∀ i, tag i < n
  group_lt : ∀ i, group i < k
  sorted : xs.Pairwise (fun i j => group i < group j ∨ (group i = group j ∧ tag i < tag j))
  total : ∀ j, mass X group xs j ≤ 1

variable {ι : Type} {B : ℕ} {D : Data ι B} {m t u : Mem} {I : Words}
    {i j k v r d x : ℕ} {P Q : ℕ → Prop} {ys zs : List ι} {a b : ι}


def Data.block (D : Data ι B) (xs : List ι) (k : ℕ) :=
  xs.filter fun i => decide (D.group i = k)

def Data.left (D : Data ι B) (xs : List ι) (k : ℕ) :=
  ((D.block xs k).map D.X.start).foldr min ((D.h:ℚ)/D.w)

def Data.right (D : Data ι B) (xs : List ι) (k : ℕ) :=
  ((D.block xs k).map D.X.stop).foldr max 0

def Data.sum (D : Data ι B) (xs : List ι) (k : ℕ) := mass D.X D.group xs k

def Data.weight (D : Data ι B) (i : ι) :=
  ((D.xs.filter fun j => decide (D.group j = D.group i ∧ D.tag j < D.tag i)).map D.X.height).sum

def Data.index (D : Data ι B) (i : ι) := ⌊D.weight i / D.H⌋₊

def Data.offset (D : Data ι B) (i : ι) := D.weight i - D.index i * D.H

abbrev Key := ℕ × ℕ
def Data.key (D : Data ι B) (i : ι) : Key := (D.group i,D.index i)

theorem Data.block_mem : a ∈ D.block ys j ↔ a ∈ ys ∧ D.group a = j := by simp [Data.block]

theorem Data.sum_le (D : Data ι B) (hy : ys.Sublist D.xs) (j : ℕ) : D.sum ys j ≤ 1 := by
  refine ((List.Sublist.map D.X.height (hy.filter _)).sum_le_sum ?_).trans (D.total j)
  intro x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  exact (D.X.pos i).le

theorem Data.weight_eq (he : D.xs = ys ++ a::zs) : D.weight a = D.sum ys (D.group a) := by
  have hh := D.sorted
  rw [he] at hh
  obtain ⟨_,hs,hl⟩ := List.pairwise_append.mp hh
  let p := fun i => decide (D.group i = D.group a ∧ D.tag i < D.tag a)
  have hy : ys.filter p = D.block ys (D.group a) := by
    refine List.filter_congr ?_
    intro i hi
    have := hl i hi a List.mem_cons_self
    simp only [p,decide_eq_decide]
    omega
  have hz : (a::zs).filter p = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · simp [p]
    have := (List.pairwise_cons.mp hs).1 _ hi
    simp [p];omega
  rw [Data.weight,he,List.filter_append,hy,hz,List.append_nil]
  rfl

theorem subfilter {p q : ι → Bool} (hl : ∀ i, p i = true → q i = true) :
    (ys.filter p).Sublist (ys.filter q) := by
  have he : (ys.filter q).filter p = ys.filter p := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro i _
    by_cases h : p i = true
    · simp [h,hl i h]
    · simp [h]
  exact he ▸ (List.filter_sublist (p := p) (l := ys.filter q))

theorem Data.index_mono (h : D.group a = D.group b) (ht : D.tag a < D.tag b) :
    D.index a ≤ D.index b := by
  apply Nat.floor_mono
  apply div_le_div_of_nonneg_right _ D.cap.le
  unfold weight
  apply List.Sublist.sum_le_sum
  · apply List.Sublist.map
    apply subfilter
    intro i hi
    simp only [decide_eq_true_eq] at hi ⊢
    exact ⟨hi.1.trans h,hi.2.trans ht⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact (D.X.pos i).le

def Prior (x y : Key) := x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 ≤ y.2)

theorem Data.ordered (D : Data ι B) : D.xs.Pairwise (fun i j => Prior (D.key i) (D.key j)) := by
  apply D.sorted.imp
  intro i j h
  exact h.imp id (fun e => ⟨e.1,Data.index_mono e.1 e.2⟩)

theorem left_step (D : Data ι B) (ys : List ι) (a : ι) (j : ℕ) :
    D.left (ys++[a]) j = if D.group a = j then min (D.left ys j) (D.X.start a)
      else D.left ys j := by
  induction ys with
  | nil => by_cases h : D.group a = j <;> simp [Data.left,Data.block,h,min_comm]
  | cons i ys ih =>
    unfold Data.left Data.block at *
    by_cases h : D.group i = j <;> simp only [List.cons_append,List.filter_cons,
      h,decide_true,decide_false,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.foldr_cons,ih]
    split <;> simp [min_assoc]

theorem right_step (D : Data ι B) (ys : List ι) (a : ι) (j : ℕ) :
    D.right (ys++[a]) j = if D.group a = j then max (D.right ys j) (D.X.stop a)
      else D.right ys j := by
  induction ys with
  | nil => by_cases h : D.group a = j <;> simp [Data.right,Data.block,h,max_comm]
  | cons i ys ih =>
    unfold Data.right Data.block at *
    by_cases h : D.group i = j <;> simp only [List.cons_append,List.filter_cons,
      h,decide_true,decide_false,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.foldr_cons,ih]
    split <;> simp [max_assoc]

theorem sum_step (D : Data ι B) (ys : List ι) (a : ι) (j : ℕ) :
    D.sum (ys++[a]) j = if D.group a = j then D.sum ys j + D.X.height a else D.sum ys j := by
  by_cases h : D.group a = j <;> simp [Data.sum,mass,List.filter_append,h]

end DSA.RAM.Grouping.Catalogue
