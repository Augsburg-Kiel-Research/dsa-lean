/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupHullRecords

@[expose] public section

namespace DSA.RAM.UnitHeap.Multi.Hull
open Exact Exact.Term Box
open scoped DSA.RAM.Block
variable {B a b n k j d i y x W z N : ℕ} {I : Words} {m t u : Mem}
   {xs ys zs : List ℕ} {e f : E} {X : Instance ℕ} {l r : ℕ → ℕ}
   {ps : Fast.Located ℕ} {q : ℕ → ℕ}

def total := length 135 / E.lit 3
def label := entry 135 (E.lit 3 * reg 1)
def group := entry 135 (E.lit 3 * reg 1 + E.lit 1) - E.lit 1
def row := entry 135 (E.lit 3 * reg 1 + E.lit 2)

theorem triple_length (L : List Job) : (L.flatMap Job.triple).length = 3*L.length := by
  induction L with
  | nil => simp
  | cons p L ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons,show p.triple.length = 3 from rfl]
    omega

theorem triple_get (L : List Job) (hi : i < L.length) :
    (L.flatMap Job.triple)[3*i]'(by rw [triple_length];omega) = L[i].id ∧
    (L.flatMap Job.triple)[3*i+1]'(by rw [triple_length];omega) = L[i].group+1 ∧
    (L.flatMap Job.triple)[3*i+2]'(by rw [triple_length];omega) = L[i].row := by
  induction L generalizing i with
  | nil => simp at hi
  | cons p L ih =>
    cases i with
    | zero => exact ⟨rfl,rfl,rfl⟩
    | succ i =>
      have hh := ih (i:=i) (by simpa using hi)
      exact hh

structure Seen (B : ℕ) (I : Words) (t : Mem) (p : Job) : Prop where
  label : Term B I t Hull.label p.id
  group : Term B I t Hull.group p.group
  row : Term B I t Hull.row p.row

theorem Catalog.seen (h : Catalog B W n X l r xs ps m) (hi : i < (stream ps).length)
    (ht : ReadOnly m t) (he : t 1 = i) : Seen B I t (stream ps)[i] := by
  have ha := ht.vector h.code
  have hb : Term B I t (E.lit 3 * reg 1) (3*i) := (lit 3).mul (register he)
  obtain ⟨hx,hy,hz⟩ := triple_get _ hi
  refine ⟨(ha.entry hb (by rw [triple_length];omega)).eq hx,?_,
    (ha.entry (hb.add (lit 2)) (by rw [triple_length];omega)).eq hz⟩
  have hg := (ha.entry (hb.add (lit 1)) (by rw [triple_length];omega)).eq hy
  exact (hg.sub (lit 1) (by omega)).eq (by omega)

theorem Catalog.total (h : Catalog B W n X l r xs ps m) (t : Mem) (ht : ReadOnly m t) :
    Term B I t Hull.total (stream ps).length := by
  exact ((ht.vector h.code).length.div (lit 3) (by decide)).eq (by rw [triple_length];omega)

theorem Catalog.unique (h : Catalog B W n X l r xs ps m)
    {p a : Job} (hp : p ∈ stream ps) (ha : a ∈ stream ps) (he : p.id = a.id) : p = a :=
  List.inj_on_of_nodup_map (h.perm.nodup_iff.mpr h.nodup) hp ha he

theorem aligned (h : Catalog B W n X l r xs ps m) (a : ℕ) (ha : a ∈ xs) :
    ∃ p ∈ stream ps, p.id = a :=
  List.mem_map.mp (h.perm.mem_iff.mpr ha)


end DSA.RAM.UnitHeap.Multi.Hull
