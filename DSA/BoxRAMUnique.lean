/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMDistinct

@[expose] public section

/-!
# Installing the increasing vector of distinct mark coordinates
-/
namespace DSA.RAM.UnitHeap
open Exact Exact.Term
open scoped DSA.RAM.Block
variable {B a b n k j d i y x : ℕ} {I : Words} {m t u : Mem}
   {xs ys zs : List ℕ} {e f : E} {P Q : Mem → Prop} {S T : ℕ → Prop} {c g : Cmd}
variable {X : Instance ℕ} {l r : ℕ → ℕ} {W : ℕ}

def arrangeKeys := sort 149 255 150 (reg 131) (put (entry 149 (reg 1)))
def positions (a d : ℕ) := tab d (length a) (put (reg 1))
def pickLast := keep 151 152 (finalTest 150)
def readAt (a k d : ℕ) := tab d (length k) (put (entry a (entry k (reg 1))))
def unique := arrangeKeys ▷ positions 150 151 ▷ pickLast ▷ readAt 150 152 153
def uniqueCost (W x : ℕ) :=
  sortCost x W 1 + (tabCost x 1 + (keepCost x 2 + tabCost x 1))
def uniqueVars (i : ℕ) :=
  (dest 255 i ∨ dest 150 i) ∨ dest 151 i ∨ dest 152 i ∨ dest 153 i

theorem arrangeKeys_spec (hx : Vector m 149 xs) (hb : ∀ i ∈ xs, i ≤ W)
    (hu : m 131 = W) (hw : W ≤ B) (I : Words) :
    Produces B I arrangeKeys m (sortCost xs.length W 1) (fun i => dest 255 i ∨ dest 150 i)
      (fun t => Vector t 150 (ascend xs)) := by
  refine sort_spec (key:=item xs) hx (fun i hi => (hb i hi).trans hw)
    ?_ (fun _ ht => register ((ht.vars _ (by decide)).trans hu)) hw ?_ ?_
  · intro i hi t _ _ he
    rw [item_get hi]
    exact fill he ((hb _ (List.getElem_mem hi)).trans hw)
  · intro i hi
    rw [item_get hi]
    exact hb _ (List.getElem_mem hi)
  · intro i hi j hj
    rw [item_get hi,item_get hj]

theorem positions_spec (hx : Vector m a xs) (I : Words) (B : ℕ)
    (hd : Slot d := by decide) (ha : Fit (length a) := by decide) :
    Produces B I (positions a d) m (tabCost xs.length 1) (dest d)
      (fun t => Vector t d (List.range xs.length)) := by
  intro hs
  have hn := hs.room
  have hh : xs.length ≤ tabCost xs.length 1 := by unfold tabCost;omega
  have he : Term B I m (length a) (List.range xs.length).length :=
    hx.length.eq List.length_range.symm
  have h := tab_spec (c:=put (reg 1)) (j:=1) he (by
    intro i hi t _ ht _
    rw [List.getElem_range]
    exact fill (register ht) (by rw [List.length_range] at hi;omega)) hd ha
  rw [List.length_range] at h
  exact h hs

theorem readAt_spec (hx : Vector m a xs) (hy : Vector m k ys)
    (hb : ∀ i ∈ xs, i ≤ B) (hr : ∀ i ∈ ys, i < xs.length) (I : Words)
    (hd : Slot d := by decide) (ha : Fit (length k) := by decide)
    (hf : Fit (entry a (entry k (reg 1))) := by decide) :
    Produces B I (readAt a k d) m (tabCost ys.length 1) (dest d)
      (fun t => Vector t d (ys.map (item xs))) := by
  refine map_spec hy ?_ hd ha
  intro i hi t ht _ hj
  have hh := hr _ (List.getElem_mem hi)
  rw [item_get hh]
  exact fill ((ht.vector hx).entry hj hh) (hb _ (List.getElem_mem hh)) hf

theorem pickLast_spec (hx : Vector m 150 xs) (hy : Vector m 151 (List.range xs.length))
    (I : Words) (B : ℕ) :
    Produces B I pickLast m (keepCost xs.length 2) (dest 152)
      (fun t => Vector t 152 ((List.range xs.length).filter (last xs))) := by
  intro hs
  have hn := hs.room
  have hl : xs.length ≤ keepCost xs.length 2 := by unfold keepCost tabCost;omega
  have he := keep_spec (test:=finalTest 150) (p:=last xs) (B:=B) (I:=I) (j:=2)
    (d:=152) hy (fun i hi => by have := List.mem_range.mp hi;omega) (by
      intro i hi t ht hj _
      rw [List.getElem_range]
      exact last_test (ht.vector hx) (by simpa using hi) hj)
  rw [List.length_range] at he
  exact he hs

theorem unique_spec (hx : Vector m 149 xs) (hb : ∀ i ∈ xs, i ≤ W)
    (hu : m 131 = W) (hw : W ≤ B) (I : Words) :
    Produces B I unique m (uniqueCost W xs.length) uniqueVars
      (fun t => Vector t 153 xs.toFinset.sort) := by
  have hp : (ascend xs).Perm xs := List.mergeSort_perm _ _
  have hb' : ∀ i ∈ ascend xs, i ≤ B := fun i hi => (hb i (hp.mem_iff.mp hi)).trans hw
  unfold unique uniqueCost uniqueVars
  refine (arrangeKeys_spec hx hb hu hw I).seq ?_
  intro t ht hv
  have h₁ := positions_spec (d:=151) hv I B
  rw [hp.length_eq] at h₁
  refine h₁.seq ?_
  intro u hu hw
  have hx' := hu.vector hv (by decide)
  rw [← hp.length_eq] at hw
  have h₂ := pickLast_spec hx' hw I B
  rw [hp.length_eq] at h₂
  refine h₂.seq ?_
  intro v hv hz
  have hy : ∀ i ∈ (List.range (ascend xs).length).filter (last (ascend xs)),
      i < (ascend xs).length := fun _ hi => List.mem_range.mp (List.mem_filter.mp hi).1
  rw [← hp.length_eq] at hz
  have h₃ := readAt_spec (d:=153) (hv.vector hx' (by decide)) hz hb' hy I
  have hh := distinct_eq xs
  unfold distinct at hh
  rw [hh] at h₃
  apply h₃.weaken _ (fun _ h => h) (fun _ _ h => h)
  have hl := List.length_filter_le (last (ascend xs)) (List.range (ascend xs).length)
  rw [List.length_range] at hl
  have := hp.length_eq
  unfold tabCost
  omega

end DSA.RAM.UnitHeap
