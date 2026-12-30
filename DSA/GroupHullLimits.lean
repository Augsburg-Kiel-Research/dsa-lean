/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupHullInverse

@[expose] public section

namespace DSA.RAM.UnitHeap.Multi.Hull
set_option maxRecDepth 4096
open Exact Exact.Term Box
open scoped DSA.RAM.Block
variable {B a b n k j d i y x W z N : ℕ} {I : Words} {m t u : Mem}
   {xs ys zs : List ℕ} {e f : E} {X : Instance ℕ} {l r : ℕ → ℕ}
   {ps : Fast.Located ℕ} {q : ℕ → ℕ}


def Lower (W : ℕ) (ps : Fast.Located ℕ) (key : ℕ → ℕ) (i : ℕ) (q : ℕ → ℕ) :=
  ∀ j < ps.length, ∀ s : ℚ, (q j:ℚ) ≤ s ↔ (W:ℚ) ≤ s ∨
    ∃ p ∈ (stream ps).take i, p.group = j ∧ (key p.id:ℚ) ≤ s

theorem Lower.step (h : Lower W ps l i q) (hi : i < (stream ps).length) :
    let p := (stream ps)[i]
    Lower W ps l (i+1) (Function.update q p.group (min (l p.id) (q p.group))) := by
  intro p j hj s
  rw [List.take_succ_eq_append_getElem hi]
  have he (f : Job → Prop) :
      (∃ x ∈ (stream ps).take i ++ [p], f x) ↔ (∃ x ∈ (stream ps).take i, f x) ∨ f p := by
    simp only [List.mem_append,List.mem_singleton]
    grind
  rw [he]
  by_cases hx : p.group = j
  · subst j
    rw [Function.update_self,Nat.cast_min,min_le_iff,h _ hj]
    simp [or_comm,or_left_comm]
  rw [Function.update_of_ne (Ne.symm hx),h j hj]
  simp [hx]

def leftCmd : Cmd :=
  let a := entry 128 label
  branch .less a (.get (cell group)) (set (cell group) a) .skip

def leftPass := change (reg 136) (reg 131) total leftCmd 137

theorem left_spec (h : Catalog B W n X l r xs ps m) (I : Words) :
    Produces B I leftPass m (fee ps.length (stream ps).length) (dest 137)
      (fun u => ∃ q, Lower W ps l (stream ps).length q ∧ Vector u 137 (fields ps.length q)) := by
  refine change_spec (P:=Lower W ps l) (register h.cardinal) (fun _ ht => register ((ht.vars 131 (by decide)).trans h.width)) h.space
    (by simp [Lower]) h.total ?_
  intro i hi t ht ht' q hq htable
  let p := (stream ps)[i]
  have hm : p ∈ stream ps := List.getElem_mem hi
  obtain ⟨hj,_⟩ := (in_stream p).mp hm
  have hh : Seen B I t p := h.seen hi ht ht'
  have ha := ((register (rfl : t 0 = t 0)).add (lit 1)).add hh.group
  have hb := ha.get (htable _ hj)
  have hc := (ht.vector h.left).field hh.label (h.id_lt _ hm)
  refine ⟨_,_,hj,?_,hq.step hi⟩
  have hu : l p.id ≤ B := (h.cap _ (h.id_lt _ hm)).1.le.trans h.space
  have hp := hc.lt hb
  unfold leftCmd
  by_cases hd : l p.id < q p.group
  · rw [min_eq_left hd.le]
    have hx := ha.save hc hu
    have hr := hp.use (d:=.skip) hd hx
    exact hr
  · rw [min_eq_right (le_of_not_gt hd)]
    have he : write t (t 0+1+p.group) (q p.group) = t := by
      rw [← htable _ hj]
      exact Function.update_eq_self ..
    rw [he]
    have hr := hp.miss (c:=set (cell group) (entry 128 label)) hd ((Runs.skip _ _ _).weaken (by decide : 0 ≤ 1))
    exact hr

def Upper (_W : ℕ) (ps : Fast.Located ℕ) (key : ℕ → ℕ) (i : ℕ) (q : ℕ → ℕ) :=
  ∀ j < ps.length, ∀ s : ℚ, s < (q j:ℚ) ↔ s < (0:ℚ) ∨
    ∃ p ∈ (stream ps).take i, p.group = j ∧ s < (key p.id:ℚ)

theorem Upper.step (h : Upper W ps r i q) (hi : i < (stream ps).length) :
    let p := (stream ps)[i]
    Upper W ps r (i+1) (Function.update q p.group (max (r p.id) (q p.group))) := by
  intro p j hj s
  rw [List.take_succ_eq_append_getElem hi]
  have he (f : Job → Prop) :
      (∃ x ∈ (stream ps).take i ++ [p], f x) ↔ (∃ x ∈ (stream ps).take i, f x) ∨ f p := by
    simp only [List.mem_append,List.mem_singleton]
    grind
  rw [he]
  by_cases hx : p.group = j
  · subst j
    rw [Function.update_self,Nat.cast_max,lt_max_iff,h _ hj]
    simp [or_comm,or_left_comm]
  rw [Function.update_of_ne (Ne.symm hx),h j hj]
  simp [hx]

def rightCmd : Cmd :=
  let a := entry 129 label
  branch .less (.get (cell group)) a (set (cell group) a) .skip

def rightPass := change (reg 136) (.lit 0) total rightCmd 138

theorem right_spec (h : Catalog B W n X l r xs ps m) (I : Words) :
    Produces B I rightPass m (fee ps.length (stream ps).length) (dest 138)
      (fun u => ∃ q, Upper W ps r (stream ps).length q ∧ Vector u 138 (fields ps.length q)) := by
  refine change_spec (P:=Upper W ps r) (register h.cardinal) (fun _ _ => lit 0) (Nat.zero_le B)
    (by simp [Upper]) h.total ?_
  intro i hi t ht ht' q hq htable
  let p := (stream ps)[i]
  have hm : p ∈ stream ps := List.getElem_mem hi
  obtain ⟨hj,_⟩ := (in_stream p).mp hm
  have hh : Seen B I t p := h.seen hi ht ht'
  have ha := ((register (rfl : t 0 = t 0)).add (lit 1)).add hh.group
  have hb := ha.get (htable _ hj)
  have hc := (ht.vector h.right).field hh.label (h.id_lt _ hm)
  refine ⟨_,_,hj,?_,hq.step hi⟩
  have hu : r p.id ≤ B := (h.cap _ (h.id_lt _ hm)).2.trans h.space
  have hp := hb.lt hc
  unfold rightCmd
  by_cases hd : q p.group < r p.id
  · rw [max_eq_left hd.le]
    have hx := ha.save hc hu
    have hr := hp.use (d:=.skip) hd hx
    exact hr
  · rw [max_eq_right (le_of_not_gt hd)]
    have he : write t (t 0+1+p.group) (q p.group) = t := by
      rw [← htable _ hj]
      exact Function.update_eq_self ..
    rw [he]
    have hr := hp.miss (c:=set (cell group) (entry 129 label)) hd ((Runs.skip _ _ _).weaken (by decide : 0 ≤ 1))
    exact hr

end DSA.RAM.UnitHeap.Multi.Hull
