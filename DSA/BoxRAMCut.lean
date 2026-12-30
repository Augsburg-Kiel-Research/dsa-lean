/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMOrders

@[expose] public section

namespace DSA.RAM.UnitHeap
open Exact Exact.Term
open scoped DSA.RAM.Block
variable {B a b n k j d i y x s : ℕ} {I : Words} {m t u : Mem}
   {xs ys zs : List ℕ} {e f : E} {P Q : Mem → Prop} {S T : ℕ → Prop} {c g : Cmd}
variable {X : Instance ℕ} {l r : ℕ → ℕ} {W : ℕ}

theorem Produces.branch {p : Guard} {R : Prop} (ht : Checks B I m p R j)
    (hy : R → Produces B I c m n S P) (hn : ¬R → Produces B I g m n S P) :
    Produces B I (p c g) m (j+n) S P := by
  intro hs
  have hh := hs.weaken (show n ≤ j+n by omega)
  by_cases hr : R
  · obtain ⟨t,he,hg,hu⟩ := hy hr hh
    exact ⟨t,ht.use hr he,hg.weaken (by omega) (fun _ h => h),hu⟩
  · obtain ⟨t,he,hg,hu⟩ := hn hr hh
    exact ⟨t,ht.miss hr he,hg.weaken (by omega) (fun _ h => h),hu⟩

def blank (d : ℕ) := tab d (.lit 0) (put (.lit 0))
def copyPtr (a d : ℕ) := set (.lit d) (reg a)

theorem blank_spec (B : ℕ) (I : Words) (m : Mem) (hd : Slot d := by decide) :
    Produces B I (blank d) m 6 (dest d) (fun u => Vector u d []) :=
  tab_spec (j:=1) (xs:=[]) (lit 0) (by intro i hi;simp at hi) hd

theorem copyPtr_spec (hx : Vector m a xs) (B : ℕ) (I : Words)
    (hd : Slot d := by decide) (ha : Fit (reg a) := by decide) :
    Produces B I (copyPtr a d) m 1 (dest d) (fun u => Vector u d xs) := by
  intro hs
  have hb : m a ≤ B := by have := hx.view.hi;have := hs.room;omega
  obtain ⟨t,he,hg,hu⟩ := scalar (register (B:=B) (I:=I) (rfl : m a = m a)) hb hd ha hs
  refine ⟨t,he,hg,hd,?_⟩
  rw [hu]
  exact hg.toKeep.slice hx.view

def margin : E := reg 132 * reg 133 * reg 133

def truncate (a d : ℕ) :=
  branch .less (length a) margin (copyPtr a d) (tab d margin (put (entry a (reg 1))))

def remainder (a d : ℕ) :=
  branch .less (length a) margin (blank d)
    (tab d (length a - margin) (put (entry a (margin + reg 1))))

theorem margin_spec (hb : m 132 = b) (hs : m 133 = s) : Term B I m margin (b*s*s) :=
  ((register hb).mul (register hs)).mul (register hs)

theorem truncate_spec (hx : Vector m a xs) (hw : ∀ i ∈ xs, i ≤ B)
    (hb : m 132 = b) (hs : m 133 = s) (I : Words)
    (hd : Slot d := by decide) (ha : Fit (reg a) := by decide)
    (he : Fit (length a) := by decide) (hf : Fit (entry a (reg 1)) := by decide) :
    Produces B I (truncate a d) m (1+tabCost xs.length 1) (dest d)
      (fun u => Vector u d (xs.take (b*s*s))) := by
  apply Produces.branch (hx.length.lt (margin_spec hb hs) he (by decide))
  · intro hn
    rw [List.take_of_length_le hn.le]
    exact (copyPtr_spec hx B I hd ha).relax (by unfold tabCost;omega) (fun _ h => h)
  · intro hn
    have hl : (xs.take (b*s*s)).length = b*s*s := by rw [List.length_take,min_eq_left (by omega)]
    have ht : Produces B I (tab d margin (put (entry a (reg 1)))) m
        (tabCost (xs.take (b*s*s)).length 1) (dest d)
        (fun u => Vector u d (xs.take (b*s*s))) := by
      refine tab_spec ((margin_spec hb hs).eq hl.symm) ?_ hd
      intro i hi t ht hj _
      rw [List.getElem_take]
      exact fill ((ht.vector hx).entry (register hj) _) (hw _ (List.getElem_mem _)) hf
    exact ht.relax (by unfold tabCost;omega) (fun _ h => h)

theorem remainder_spec (hx : Vector m a xs) (hw : ∀ i ∈ xs, i ≤ B)
    (hb : m 132 = b) (hs : m 133 = s) (I : Words)
    (hd : Slot d := by decide) (he : Fit (length a) := by decide)
    (hf : Fit (entry a (margin + reg 1)) := by decide)
    (hg : Fit (length a - margin) := by decide) :
    Produces B I (remainder a d) m (1+tabCost xs.length 1) (dest d)
      (fun u => Vector u d (xs.drop (b*s*s))) := by
  apply Produces.branch (hx.length.lt (margin_spec hb hs) he (by decide))
  · intro hn
    rw [List.drop_eq_nil_of_le hn.le]
    exact (blank_spec B I m hd).relax (by unfold tabCost;omega) (fun _ h => h)
  · intro hn
    have hl : (xs.drop (b*s*s)).length = xs.length - b*s*s := List.length_drop
    have htt : Produces B I (tab d (length a - margin) (put (entry a (margin + reg 1)))) m
        (tabCost (xs.drop (b*s*s)).length 1) (dest d)
        (fun u => Vector u d (xs.drop (b*s*s))) := by
      refine tab_spec ((hx.length.sub (margin_spec hb hs) (by omega)).eq hl.symm) ?_ hd hg
      intro i hi t ht hj _
      rw [List.getElem_drop]
      exact fill ((ht.vector hx).entry
        ((margin_spec (ht.reg hb) (ht.reg hs)).add (register hj)) _) (hw _ (List.getElem_mem _)) hf
    exact htt.relax (by unfold tabCost;omega) (fun _ h => h)

def paste (a b d : ℕ) := make d (append (vector a) (vector b))

theorem paste_spec (hx : Vector m a xs) (hy : Vector m b ys)
    (hw : ∀ i ∈ xs, i ≤ B) (hw' : ∀ i ∈ ys, i ≤ B) (I : Words)
    (hd : Slot d := by decide) (he : Fit (length a + length b) := by decide)
    (hf : ((append (vector a) (vector b)).part (reg 1)).fit = true := by decide) :
    Produces B I (paste a b d) m (tabCost (xs.length+ys.length) 2) (dest d)
      (fun u => Vector u d (xs++ys)) := by
  have hh := make_spec (I:=I) ((hx.describes hw).append (hy.describes hw')) hd he hf
  rw [List.length_append] at hh
  exact hh

end DSA.RAM.UnitHeap
