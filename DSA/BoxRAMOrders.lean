/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMUnitCost
public import DSA.BoxRAMUnitSpec

@[expose] public section

namespace DSA.RAM.UnitHeap
open Exact Exact.Term
open scoped DSA.RAM.Block
variable {B a b n k j d i y x s : ℕ} {I : Words} {m t u : Mem}
   {xs ys zs : List ℕ} {e f : E} {P Q : Mem → Prop} {S T : ℕ → Prop} {c g : Cmd}
variable {X : Instance ℕ} {l r : ℕ → ℕ} {W : ℕ}

/-- The extra slot is private to the stable sorting pass. -/
def zone (a d : ℕ) (i : ℕ) := (a ≤ i ∧ i ≤ d) ∨ i = 255
instance (a d i : ℕ) : Decidable (zone a d i) := by unfold zone; infer_instance

theorem Grew.reg {v : ℕ} (h : Grew S m t n) (he : m i = v)
    (hi : ¬ S i := by decide) (hs : Slot i := by decide) : t i = v :=
  (h.vars _ hs hi).trans he

theorem Produces.relax (h : Produces B I c m n S P) (hk : n ≤ k)
    (hst : ∀ i, S i → T i) : Produces B I c m k T P :=
  h.weaken hk hst (fun _ _ hp => hp)

theorem Produces.done (h : Produces B I c m n S P)
    (hp : ∀ t, Grew S m t n → P t → Q t) : Produces B I c m n S Q :=
  h.weaken le_rfl (fun _ h => h) hp

theorem ReadOnly.reg {v : ℕ} (h : ReadOnly m t) (he : m i = v)
    (hs : Slot i := by decide) : t i = v := (h.vars _ hs).trans he

def widthSort (a d : ℕ) (e : E) := sort a 255 d (reg 131) (put e)

theorem widthSort_spec {f : ℕ → ℕ} {rel : ℕ → ℕ → Bool}
    (h : Input B W n X l r m) (hx : Vector m a xs) (hl : Labels n xs)
    (hv : ∀ i, i < n → f i ≤ W)
    (step : ∀ i (hi : i < xs.length), ∀ t, ReadOnly m t → Term B I t (reg 1) i →
      Term B I t (entry a (reg 1)) xs[i] → Term B I t e (f xs[i]))
    (hr : ∀ i < n, ∀ j < n, decide (f i ≤ f j) = rel i j)
    (hd : Slot d := by decide) (hne : a ≠ 255 := by decide)
    (he : Fit (length a) := by decide) (hf : Fit e := by decide)
    (hg : Fit (entry a (entry 255 (reg 1))) := by decide) :
    Produces B I (widthSort a d e) m (sortCost xs.length W 1)
      (changes d) (fun u => Vector u d (xs.mergeSort rel)) := by
  refine sort_spec (key:=fun i => f (item xs i)) hx (h.small hl) ?_
    (fun _ ht => register (ht.reg h.width)) h.space ?_ ?_ hd (by decide)
    hne he (by decide) (by decide) hg
  · intro i hi t ht hj hu
    rw [item_get hi]
    exact fill (step i hi t ht hj hu) ((hv _ (hl _ (List.getElem_mem hi))).trans h.space) hf
  · intro i hi
    rw [item_get hi]
    exact hv _ (hl _ (List.getElem_mem hi))
  · intro i hi j hj
    rw [item_get hi,item_get hj]
    exact hr _ (hl _ (List.getElem_mem hi)) _ (hl _ (List.getElem_mem hj))

def startSort (a d : ℕ) := widthSort a d (entry 128 (entry a (reg 1)))
def stopSort (a d : ℕ) := widthSort a d (reg 131 - entry 129 (entry a (reg 1)))
def backSort (a d : ℕ) := widthSort a d (reg 131 - entry 128 (entry a (reg 1)))

theorem startSort_spec (h : Input B W n X l r m) (hx : Vector m a xs) (hl : Labels n xs)
    (I : Words) (hd : Slot d := by decide) (hne : a ≠ 255 := by decide)
    (he : Fit (length a) := by decide) (hf : Fit (entry 128 (entry a (reg 1))) := by decide)
    (hg : Fit (entry a (entry 255 (reg 1))) := by decide) :
    Produces B I (startSort a d) m (sortCost xs.length W 1)
      (changes d) (fun u => Vector u d ((Box.byStart X).sort xs)) := by
  refine widthSort_spec (f:=l) h hx hl (fun i hi => (h.cap i hi).1.le) ?_ ?_ hd hne he hf hg
  · intro i hi t ht _ hj
    exact (ht.vector h.left).field hj (hl _ (List.getElem_mem hi))
  · intro i hi j hj
    simp [h.ranked.start]

theorem stopSort_spec (h : Input B W n X l r m) (hx : Vector m a xs) (hl : Labels n xs)
    (I : Words) (hd : Slot d := by decide) (hne : a ≠ 255 := by decide)
    (he : Fit (length a) := by decide)
    (hf : Fit (reg 131 - entry 129 (entry a (reg 1))) := by decide)
    (hg : Fit (entry a (entry 255 (reg 1))) := by decide) :
    Produces B I (stopSort a d) m (sortCost xs.length W 1)
      (changes d) (fun u => Vector u d ((Box.byStop X).sort xs)) := by
  refine widthSort_spec (f:=fun i => W-r i) h hx hl (fun _ _ => Nat.sub_le _ _) ?_ ?_
    hd hne he hf hg
  · intro i hi t ht _ hj
    have hu := hl _ (List.getElem_mem hi)
    exact (register (ht.reg h.width)).sub ((ht.vector h.right).field hj hu) (h.cap _ hu).2
  · intro i hi j hj
    simp only [h.ranked.stop,Nat.cast_le]
    have := h.cap _ hi
    have := h.cap _ hj
    rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
    omega

theorem backSort_spec (h : Input B W n X l r m) (hx : Vector m a xs) (hl : Labels n xs)
    (I : Words) (hd : Slot d := by decide) (hne : a ≠ 255 := by decide)
    (he : Fit (length a) := by decide)
    (hf : Fit (reg 131 - entry 128 (entry a (reg 1))) := by decide)
    (hg : Fit (entry a (entry 255 (reg 1))) := by decide) :
    Produces B I (backSort a d) m (sortCost xs.length W 1)
      (changes d) (fun u => Vector u d (Rows.descending X xs)) := by
  refine widthSort_spec (f:=fun i => W-l i) h hx hl (fun _ _ => Nat.sub_le _ _) ?_ ?_
    hd hne he hf hg
  · intro i hi t ht _ hj
    have hu := hl _ (List.getElem_mem hi)
    exact (register (ht.reg h.width)).sub ((ht.vector h.left).field hj hu) (h.cap _ hu).1.le
  · intro i hi j hj
    simp only [h.ranked.start,Nat.cast_le]
    have := h.cap _ hi
    have := h.cap _ hj
    rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
    omega

theorem sort_bound (W n : ℕ) : sortCost n W 1 ≤ 49*unitCost W*(n+1) := by
  apply (sortCost_bound n W 1).trans
  rw [mul_right_comm]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (unit_size W))

end DSA.RAM.UnitHeap
