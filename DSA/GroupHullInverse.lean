/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupHullLookup

@[expose] public section

namespace DSA.RAM.UnitHeap.Multi.Hull
open Exact Exact.Term Box
open scoped DSA.RAM.Block
variable {B a b n k j d i y x W z N : ℕ} {I : Words} {m t u : Mem}
   {xs ys zs : List ℕ} {e f : E} {X : Instance ℕ} {l r : ℕ → ℕ}
   {ps : Fast.Located ℕ} {q : ℕ → ℕ}

def back (d : ℕ) (e : E) :=
  change (reg 130) (.lit 0) total (set (cell label) e) d

def indexAt (ps : Fast.Located ℕ) (value : Job → ℕ) (i : ℕ) (q : ℕ → ℕ) :=
  ∀ p ∈ (stream ps).take i, q p.id = value p

def Index (ps : Fast.Located ℕ) (value : Job → ℕ) (q : ℕ → ℕ) :=
  ∀ p ∈ stream ps, q p.id = value p

theorem back_spec (h : Catalog B W n X l r xs ps m) (value : Job → ℕ)
    (hv : ∀ p ∈ stream ps, value p ≤ B)
    (read : ∀ t p, Seen B I t p → Term B I t e (value p))
    (hd : Slot d := by decide) (fe : Fit e := by decide) :
    Produces B I (back d e) m (fee n (stream ps).length) (dest d)
      (fun u => ∃ q, Index ps value q ∧ Vector u d (fields n q)) := by
  have hh : ∀ i < (stream ps).length, ∀ t, ReadOnly m t → t 1 = i →
      ∀ q, indexAt ps value i q → (∀ j < n, t (t 0+1+j) = q j) →
      ∃ j y, j < n ∧ Runs B I (set (cell label) e) t (write t (t 0+1+j) y) 2 ∧
        indexAt ps value (i+1) (Function.update q j y) := by
    intro i hi t ht ht' q hq _
    let p := (stream ps)[i]
    have hm : p ∈ stream ps := List.getElem_mem hi
    have hu : Seen B I t p := h.seen hi ht ht'
    have hw := ((register (rfl : t 0 = t 0)).add (lit 1)).add hu.label
    refine ⟨_,_,h.id_lt p hm,(hw.save (read _ _ hu) (hv _ hm) (by decide) fe).weaken (by decide),?_⟩
    intro a ha
    rw [List.take_succ_eq_append_getElem hi,List.mem_append,List.mem_singleton] at ha
    by_cases he : a.id = p.id
    · have hmem : a ∈ stream ps := ha.elim (fun h => List.mem_of_mem_take h)
        (fun h => h.symm ▸ hm)
      rw [h.unique hmem hm he,Function.update_self]
    rw [Function.update_of_ne he]
    exact hq _ (ha.resolve_right (fun he' => he (congrArg Job.id he')))
  have ht := change_spec (P:=indexAt ps value) (register h.count) (fun _ _ => lit 0)
    (Nat.zero_le B) (by simp [indexAt]) h.total hh hd
  simpa only [back,indexAt,List.take_length,Index] using ht

theorem parent_spec (h : Catalog B W n X l r xs ps m) (I : Words) :
    Produces B I (back 139 group) m (fee n (stream ps).length) (dest 139)
      (fun u => ∃ q, Index ps Job.group q ∧ Vector u 139 (fields n q)) := by
  apply back_spec h Job.group _ (fun _ _ hp => hp.group)
  intro p hp
  obtain ⟨hi,_⟩ := (in_stream p).mp hp
  exact hi.le.trans (h.groups.trans (h.labels.trans h.space))

theorem row_spec (h : Catalog B W n X l r xs ps m) (I : Words) :
    Produces B I (back 140 row) m (fee n (stream ps).length) (dest 140)
      (fun u => ∃ q, Index ps Job.row q ∧ Vector u 140 (fields n q)) :=
  back_spec h Job.row h.rowBound (fun _ _ hp => hp.row)


end DSA.RAM.UnitHeap.Multi.Hull
