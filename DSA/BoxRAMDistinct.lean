/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMSelect

@[expose] public section

/-!
# Removing duplicate keys from a sorted vector

The position filter keeps precisely the final occurrence of
each run. It tests the successor entry only when it exists.
-/
namespace DSA.RAM.UnitHeap
open Exact Exact.Term
open scoped DSA.RAM.Block
variable {B a b n k j d i y x : ℕ} {I : Words} {m t u : Mem}
   {xs ys zs : List ℕ} {e f : E} {P Q : Mem → Prop} {S T : ℕ → Prop} {c g : Cmd}
variable {X : Instance ℕ} {l r : ℕ → ℕ} {W : ℕ}

def last (xs : List ℕ) (i : ℕ) :=
  decide (i+1 = xs.length ∨ item xs i ≠ item xs (i+1))
def distinct (xs : List ℕ) := ((List.range xs.length).filter (last xs)).map (item xs)

theorem last_cons (a : ℕ) (xs : List ℕ) (i : ℕ) : last (a::xs) (i+1) = last xs i := by
  rw [Bool.eq_iff_iff,last,last,decide_eq_true_eq,decide_eq_true_eq];simp [item]

theorem distinct_cons (a : ℕ) (xs : List ℕ) :
    distinct (a::xs) = if last (a::xs) 0 then a::distinct xs else distinct xs := by
  have hh : last (a::xs) ∘ Nat.succ = last xs := funext (last_cons _ _)
  have he : item (a::xs) ∘ Nat.succ = item xs := by funext i;simp [item]
  rw [distinct,List.length_cons,List.range_succ_eq_map,List.filter_cons,List.filter_map,hh]
  split <;> simp [item,List.map_map,distinct]

theorem distinct_sorted (ho : xs.Pairwise (· ≤ ·)) : distinct xs = xs.dedup := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [distinct_cons,ih (List.pairwise_cons.mp ho).2]
    cases xs with
    | nil => simp [last]
    | cons b ys =>
      by_cases hh : a = b
      · subst b
        rw [List.dedup_cons_of_mem List.mem_cons_self,ite_eq_right (by simp [last,item])]
      · have hb := (List.pairwise_cons.mp ho).1 b List.mem_cons_self
        have hn : a ∉ b::ys := by
          intro h
          rcases List.mem_cons.mp h with h|h
          · exact hh h
          · exact hh (le_antisymm hb
              ((List.pairwise_cons.mp (List.pairwise_cons.mp ho).2).1 a h))
        rw [List.dedup_cons_of_notMem hn,ite_eq_left (by simp [last,item,hh])]

def ascend (xs : List ℕ) := xs.mergeSort fun i j => decide (i ≤ j)

theorem ascend_sorted (xs : List ℕ) : (ascend xs).Pairwise (· ≤ ·) := by
  have h := (keyOrder id).sorted xs
  exact h.imp (fun he => of_decide_eq_true he)

theorem distinct_eq (xs : List ℕ) : distinct (ascend xs) = xs.toFinset.sort := by
  have hp : (ascend xs).Perm xs := List.mergeSort_perm _ _
  rw [distinct_sorted (ascend_sorted _)]
  have he : (ascend xs).dedup.toFinset = xs.toFinset := by
    ext i
    simp [hp.mem_iff]
  rw [← he]
  exact ((List.toFinset_sort _ (List.nodup_dedup _)).mpr
    ((ascend_sorted xs).sublist (List.dedup_sublist _))).symm

def finalTest (a : ℕ) :=
  disjunction (branch .equal (reg 1 + E.lit 1) (length a))
    (negate (branch .equal (entry a (reg 1)) (entry a (reg 1 + E.lit 1))))

theorem last_test (h : Vector m a xs) (hi : i < xs.length) (hj : Term B I m (reg 1) i)
    (hl : Fit (length a) := by decide) (ha : Fit (entry a (reg 1)) := by decide)
    (hb : Fit (entry a (reg 1 + E.lit 1)) := by decide) :
    Checks B I m (finalTest a) (last xs i = true) 2 := by
  have he := (hj.add (lit 1)).equal h.length (by decide) hl
  by_cases hk : i+1 = xs.length
  · have hh : last xs i = true := by simp [last,hk]
    intro c d u n hy _
    exact (he.use (d:=_) hk (hy hh)).weaken (by omega)
  · have hv := ((h.entry hj hi).equal (h.entry (hj.add (lit 1)) (by omega)) ha hb).not
    exact (he.or hv).congr (by simp [last,item_get hi,item_get (by omega : i+1 < xs.length)])

end DSA.RAM.UnitHeap
