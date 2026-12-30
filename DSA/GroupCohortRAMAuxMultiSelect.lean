/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupCohortRAMAuxMultiTools

@[expose] public section

namespace DSA.RAM.UnitHeap.Multi
open Exact Exact.Term
open scoped DSA.RAM.Block
variable {B W n i j k d a x y w : ℕ} {D : Data B W} {P A : Pool W}
    {S T : ℕ → Prop} {m t u : Mem} {I : Words} {f g : ℕ → ℕ} {e : E}
    {c o z : Cmd} {xs ys : List ℕ}


structure Cycle (D : Data B W) (k j : ℕ) (P : Pool W) (m : Mem) : Prop where
  ready : Ready D m
  state : Local D P m
  band : m 204 = j
  col : m 205 = k

structure ActiveBand (D : Data B W) (k j : ℕ) (P : Pool W) : Prop where
  b : Bounds D
  h : Column D k (j+1) P
  lower : 2*D.p ≤ k
  upper : k < 4*D.p
  band : j < D.J

theorem Cycle.keep (h : Cycle D k j P m) (hg : Grew S m t w)
    (hs : ∀ i, 191 ≤ i → i ≤ 205 → ¬ S i) (hw : ¬ S 131 := by decide)
    (hp : ¬ S 222 := by decide) : Cycle D k j P t :=
  ⟨h.ready.keep hg (fun i hi hj => hs i hi (by omega)) hw hp,
    h.state.keep hg (fun i hi hj => hs i (by omega) (by omega)),
    hg.reg h.band (hs _ (by decide) (by decide)),hg.reg h.col (hs _ (by decide) (by decide))⟩

theorem ActiveBand.size (v : ActiveBand D k j P) : P.deck.size ≤ D.n :=
  v.h.size.trans (D.current_le k _)

theorem ActiveBand.width (v : ActiveBand D k j P) : P.deck.size + D.n ≤ W :=
  (show P.deck.size+D.n ≤ 2*D.n by have := v.size;omega).trans v.b.count

theorem ActiveBand.room (v : ActiveBand D k j P) : P.deck.size + D.n ≤ B := v.width.trans v.b.wb

theorem ActiveBand.length (v : ActiveBand D k j P) : (D.feed P k j).length ≤ D.n :=
  v.h.feed_len.trans (D.current_le _ _)

def select (e : E) := conjunction (branch .equal (entry 197 e) (reg 205))
  (branch .equal (entry 196 e) (reg 204))

theorem Cycle.select (h : Cycle D k j P m) (he : Term B I t e i) (hi : i < D.n)
    (ht : ReadOnly m t) (ha : Fit (entry 197 e) := by decide)
    (hb : Fit (entry 196 e) := by decide) :
    Checks B I t (Multi.select e) (D.col i = k ∧ D.band i = j) (1+1) :=
  (((ht.vector h.ready.col).field he hi).equal (register (ht.reg h.col)) ha).and
    (((ht.vector h.ready.band).field he hi).equal (register (ht.reg h.band)) hb)

def children := tab 206 (reg 193)
  (branch .less (entry 202 (reg 1)) (reg 193) (put (entry 202 (reg 1)))
    (select (reg 1) (put (length 200 + reg 1)) (put (length 200 + reg 193))))

theorem children_spec (v : ActiveBand D k j P) (h : Cycle D k j P m) (I : Words) :
    Produces B I children m (tabCost D.n 4) (dest 206)
      (fun t => Vector t 206 (fields D.n (D.child P k j))) := by
  refine tab_field (register h.ready.count) ?_
  intro i hi t ht he
  have ha := (ht.vector h.state.host).field he hi
  have hn := register (B:=B) (I:=I) (ht.reg h.ready.count)
  have hc := field_size (B:=B) (I:=I) (ht.vector h.state.left)
  have := v.room
  unfold Data.child
  refine Fills.branch (n:=3) (ha.lt hn) ?_ ?_
  · intro hm
    rw [ite_eq_left hm]
    exact (fill ha (by omega)).weaken (by decide)
  · intro hm
    rw [ite_eq_right hm]
    refine Fills.branch (n:=1) (h.select he hi ht) ?_ ?_
    · intro hy
      rw [ite_eq_left (D.mem_fresh.mpr ⟨hi,hy⟩)]
      exact fill (hc.add he) (by omega)
    · intro hy
      rw [ite_eq_right (fun hs => hy (D.mem_fresh.mp hs).2)]
      exact fill (hc.add hn) v.room

def selected := keep 198 207 (select (entry 198 (reg 1)))

theorem selected_spec (v : ActiveBand D k j P) (h : Cycle D k j P m) (I : Words) :
    Produces B I selected m (keepCost D.n 2) (dest 207)
      (fun t => Vector t 207 (D.fresh k j)) := by
  have hh : Produces B I selected m (keepCost (List.range D.n).length 2) (dest 207)
      (fun t => Vector t 207 (D.fresh k j)) := by
    refine keep_spec h.ready.jobs (fun _ hi => (List.mem_range.mp hi).le.trans v.b.nb) ?_
    intro i hi t ht _ he
    exact (h.select he (List.mem_range.mp (List.getElem_mem hi)) ht).congr
      (decide_eq_true_iff.symm)
  rwa [List.length_range] at hh

def first : Recipe := ⟨length 200,fun i => .val i⟩
def second : Recipe := ⟨length 207,fun i => .val (length 200 + entry 207 i)⟩
def concat := make 134 (append first second)

theorem concat_spec (v : ActiveBand D k j P) (h : Cycle D k j P m)
    (hy : Vector m 207 (D.fresh k j)) (I : Words) :
    Produces B I concat m (tabCost D.n 2) (dest 134) (fun u => Vector u 134 (D.feed P k j)) := by
  have hh := v.room
  have h₁ : Describes B I m first (List.range P.deck.size) := by
    refine ⟨fun _ hi => by have := List.mem_range.mp hi;omega,?_,?_⟩
    · intro t ht
      rw [List.length_range]
      exact field_size (ht.vector h.state.left)
    · intro i hi t ht e he
      rw [List.getElem_range];exact .val he
  have h₂ : Describes B I m second ((D.fresh k j).map (P.deck.size+·)) := by
    refine ⟨?_,?_,?_⟩
    · intro i hi
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
      have := (D.mem_fresh.mp ha).1;omega
    · intro t ht
      rw [List.length_map]
      exact (ht.vector hy).length
    · intro i hi t ht e he
      rw [List.getElem_map]
      exact .val ((field_size (ht.vector h.state.left)).add
        ((ht.vector hy).entry he (by simpa using hi)))
  have hz := make_spec (d:=134) (h₁.append h₂)
  change Produces _ _ _ _ (tabCost (D.feed P k j).length 2) _ _ at hz
  exact hz.relax (by have := v.length;unfold tabCost;omega) (fun _ h => h)

end DSA.RAM.UnitHeap.Multi
