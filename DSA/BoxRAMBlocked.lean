/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMRegions

@[expose] public section

namespace DSA.RAM.UnitHeap
open Exact Exact.Term
open scoped DSA.RAM.Block
variable {B a b n k j d i y x s : ℕ} {I : Words} {m t u : Mem}
   {xs ys zs : List ℕ} {e f : E} {P Q : Mem → Prop} {S T : ℕ → Prop} {c g : Cmd}
variable {X : Instance ℕ} {l r : ℕ → ℕ} {W : ℕ}

variable {f' : ℕ → ℕ}

def enumerate (d : ℕ) (size : E) := tab d size (put (reg 1))

theorem enumerate_spec (h : Term B I m e n) (hn : n ≤ B)
    (hd : Slot d := by decide) (he : Fit e := by decide) :
    Produces B I (enumerate d e) m (tabCost n 1) (dest d)
      (fun t => Vector t d (List.range n)) := by
  have hh : Term B I m e (List.range n).length := h.eq List.length_range.symm
  have hw : Produces B I (enumerate d e) m (tabCost (List.range n).length 1)
      (dest d) (fun t => Vector t d (List.range n)) := by
    refine tab_spec hh ?_ hd he
    intro i hi t ht hj _
    rw [List.getElem_range]
    exact fill (register hj) ((by simpa using hi : i < n).le.trans hn)
  rw [List.length_range] at hw
  exact hw

def reverseVec (a d : ℕ) :=
  tab d (length a) (put (entry a (length a - E.lit 1 - reg 1)))

theorem reverseVec_spec (h : Vector m a xs) (hw : ∀ i ∈ xs, i ≤ B) (I : Words)
    (hd : Slot d := by decide) (he : Fit (length a) := by decide)
    (hf : Fit (entry a (length a - E.lit 1 - reg 1)) := by decide) :
    Produces B I (reverseVec a d) m (tabCost xs.length 1) (dest d)
      (fun t => Vector t d xs.reverse) := by
  have hh : Term B I m (length a) xs.reverse.length := h.length.eq List.length_reverse.symm
  have hv : Produces B I (reverseVec a d) m (tabCost xs.reverse.length 1)
      (dest d) (fun t => Vector t d xs.reverse) := by
    refine tab_spec hh ?_ hd he
    intro i hi t ht hj _
    rw [List.getElem_reverse]
    rw [List.length_reverse] at hi
    have hu := ht.vector h
    exact fill (hu.entry ((hu.length.sub (lit 1) (by omega)).sub (register hj) (by omega))
      (by omega)) (hw _ (List.getElem_mem _)) hf
  rw [List.length_reverse] at hv
  exact hv

def blocked :=
  enumerate 147 (length 141) ▷ keep 147 148 used ▷
    tab 149 (length 148) (put (entry 139 (entry 148 (reg 1))))

theorem blocked_spec (hy : Vector m 141 ys) (hf : Vector m 142 (flags l r xs ys))
    (hr : Vector m 139 (ys.map f')) (hw : ∀ i ∈ ys, f' i ≤ B) (hh : ys.length ≤ B)
    (I : Words) :
    Produces B I blocked m (20*(ys.length+1)) (zone 147 149)
      (fun t => Vector t 149 (Rows.forbidden l r f' xs ys)) := by
  let p := fun i => (Marks.status l r i xs).used
  let qs := List.range ys.length
  let zs := qs.filter (p ∘ item ys)
  have he : Rows.forbidden l r f' xs ys = zs.map (f' ∘ item ys) := by
    have ht : ys.filter p = zs.map (item ys) := by
      unfold zs qs
      rw [← List.filter_map,map_range]
    change (ys.filter p).map f' = _
    rw [ht,List.map_map]
  have hq : qs.length = ys.length := List.length_range
  have hz : zs.length ≤ ys.length := (List.length_filter_le _ _).trans hq.le
  refine (enumerate_spec (d:=147) (I:=I) hy.length hh).step
    (by unfold zone dest;omega) (by unfold tabCost;omega) ?_
  intro m₁ g₁ y₁
  have ht : Produces B I (keep 147 148 used) m₁ (keepCost qs.length 1)
      (dest 148) (fun u => Vector u 148 zs) := by
    refine keep_spec y₁ (fun i hi => (List.mem_range.mp hi).le.trans hh) ?_
    intro i hi t ht hj _
    rw [List.getElem_range,Function.comp_apply,item_get (show i < ys.length by omega)]
    exact checks_used (ht.vector (g₁.vector hf (by decide))) _ hj
  refine ht.step (by unfold zone dest;omega) (by unfold keepCost tabCost;omega) ?_
  intro m₂ g₂ y₂
  rw [he]
  have hr' := g₂.vector (g₁.vector hr (by decide)) (by decide)
  have ht' := map_spec (I:=I) (B:=B) (j:=1) (f:=f' ∘ item ys)
    (c:=put (entry 139 (entry 148 (reg 1)))) y₂ (fun i hi t ht _ hj => by
      have hh' : zs[i] < ys.length := List.mem_range.mp
        (List.mem_filter.mp (List.getElem_mem hi)).1
      rw [Function.comp_apply,item_get hh']
      have hu := (ht.vector hr').entry hj (by rw [List.length_map];exact hh')
      rw [List.getElem_map] at hu
      exact fill hu (hw _ (List.getElem_mem _))) (d:=149)
  exact ht'.relax (by unfold keepCost tabCost;omega) (by unfold zone dest;omega)

end DSA.RAM.UnitHeap
