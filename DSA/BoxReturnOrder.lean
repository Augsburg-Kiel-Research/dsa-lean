/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMReturn

@[expose] public section

namespace DSA.RAM.UnitHeap.Recovery
open Exact Exact.Term
open Exact.VectorSort (indices)
open scoped DSA.RAM.Block
variable {B a b n k j d i y x s W K : ℕ} {I : Words} {m t u : Mem}
   {xs ys zs is : List ℕ} {e : E} {S : ℕ → Prop} {X : Instance ℕ} {l r f : ℕ → ℕ}


def key (l : ℕ → ℕ) (xs : List ℕ) (i : ℕ) := l (item xs i)
def sorted (l : ℕ → ℕ) (xs : List ℕ) (W : ℕ) := indices (key l xs) xs.length W.size
def sortLabels := order 150 (length 166) (reg 131) (put (entry 128 (entry 166 (reg 1))))

theorem perm (l : ℕ → ℕ) (xs : List ℕ) (W : ℕ) :
    (sorted l xs W).Perm (List.range xs.length) := VectorSort.perm ..

theorem key_le (h : Input B W n X l r m) (hl : Labels n xs) (i : ℕ) (hi : i < xs.length) :
    key l xs i ≤ W := by
  rw [key,item_get hi]
  exact (h.cap _ (hl _ (List.getElem_mem hi))).1.le

theorem sorted_eq (h : Input B W n X l r m) (hl : Labels n xs) :
    (sorted l xs W).map (item xs) = (Box.byStart X).sort xs := by
  refine stable_reorder (key_le h hl) ?_
  intro i hi j hj
  simp [key,item_get hi,item_get hj,h.ranked.start]

theorem sorted_spec (h : Input B W n X l r m) (hl : Labels n xs)
    (hx : Vector m 166 xs) (I : Words) :
    Produces B I sortLabels m (49*traffic W xs.length) (dest 150)
      (fun t => Vector t 150 (sorted l xs W)) := by
  have hh : orderCost xs.length W 1 ≤ 49*traffic W xs.length :=
    (Nat.le_add_right _ _).trans (sort_traffic W (le_refl xs.length))
  refine Produces.relax (indexed_spec (I:=I) (j:=1) hx.length ?_
    (fun t ht => register (ht.reg h.width)) h.space (key_le h hl)) hh (fun _ h => h)
  intro i hi t ht hj
  have hu := (ht.vector h.left).field ((ht.vector hx).entry hj hi) (hl _ (List.getElem_mem hi))
  rw [key,item_get hi]
  exact fill hu ((h.cap _ (hl _ (List.getElem_mem hi))).1.le.trans h.space)

def chosen (f : ℕ → ℕ) (b j : ℕ) (i : ℕ) := decide (f i / b = j)
def picks (f : ℕ → ℕ) (b j : ℕ) (xs is : List ℕ) := is.filter (chosen f b j ∘ item xs)
def guardBand := branch .equal (entry 167 (entry 150 (reg 1)) / reg 132)
  (reg 151 - E.lit 1)
def select := keep 150 153 guardBand

theorem picked_eq (h : Input B W n X l r m) (hl : Labels n xs) (f : ℕ → ℕ) (b j : ℕ) :
    (picks f b j xs (sorted l xs W)).map (item xs) =
      ((Box.byStart X).sort xs).filter (chosen f b j) := by
  rw [← sorted_eq h hl,List.filter_map];rfl

theorem picked (l f : ℕ → ℕ) (b j W : ℕ) (xs : List ℕ) :
    Labels xs.length (picks f b j xs (sorted l xs W)) :=
  fun _ hi => List.mem_range.mp ((perm ..).mem_iff.mp (List.mem_filter.mp hi).1)

theorem reduceLen (l f : ℕ → ℕ) (b j W : ℕ) (xs : List ℕ) :
    (picks f b j xs (sorted l xs W)).length ≤ xs.length :=
  (List.length_filter_le _ _).trans ((perm l xs W).length_eq.trans List.length_range).le

theorem color (h : Vector m 167 (xs.map f)) (he : Term B I m e i) (hi : i < xs.length) :
    Term B I m (entry 167 e) (f (item xs i)) := by
  rw [item_get hi]
  have ht := h.entry he (show i < (xs.map f).length by simpa)
  rw [List.getElem_map] at ht
  exact ht

theorem select_spec (h : Params B W n b s X l r m) (hx : Pair B 166 167 xs f m)
    (ho : Vector m 150 (sorted l xs W)) (hj : m 151 = j+1) (hw : xs.length ≤ W) (I : Words) :
    Produces B I select m (keepCost xs.length 1) (dest 153)
      (fun u => Vector u 153 (picks f b j xs (sorted l xs W))) := by
  have hv : Labels xs.length (sorted l xs W) := fun i hi => List.mem_range.mp ((perm ..).mem_iff.mp hi)
  have he := (perm l xs W).length_eq.trans List.length_range
  conv => arg 5;rw [← he]
  refine keep_spec ho (fun i hi => (hv _ hi).le.trans (hw.trans h.space)) ?_
  intro i hi t ht _ hj'
  have hu := color (ht.vector hx.colors.toVector) hj' (hv _ (List.getElem_mem hi))
  have hr := hu.div (register (ht.reg h.rows)) h.bp
  have hg := ((register (B:=B) (I:=I) (ht.reg hj)).sub (lit 1) (by omega)).eq (Nat.add_sub_cancel ..)
  simp only [Function.comp_apply,chosen,decide_eq_true_eq]
  exact hr.equal hg

end DSA.RAM.UnitHeap.Recovery
