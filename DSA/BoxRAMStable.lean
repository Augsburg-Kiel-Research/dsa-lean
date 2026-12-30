/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMSort

@[expose] public section

/-!
# Stable rearrangement of a vector of labels

Radix sorting returns indices. Reading back the original vector at
those positions returns exactly the list produced by stable merge
sort, including all ties and repeated labels.
-/
namespace DSA.RAM.UnitHeap
open Exact Exact.Term
open scoped DSA.RAM.Block
variable {B a b n k j d i y x : ℕ} {I : Words} {m t u : Mem}
   {xs ys zs : List ℕ} {e f : E} {P Q : Mem → Prop} {S T : ℕ → Prop} {c g : Cmd}
open Exact.VectorSort (indices Before)
open Box.Fast (Stable earlier)

variable {U : ℕ} {key : ℕ → ℕ} {rel : ℕ → ℕ → Bool}

def keyOrder (key : ℕ → ℕ) : Stable ℕ :=
  ⟨fun i j => decide (key i ≤ key j),
    by intro i j k hi hj;exact decide_eq_true (le_trans (of_decide_eq_true hi) (of_decide_eq_true hj)),
    by intro i j;simp [le_total]⟩

theorem order_sorted (key : ℕ → ℕ) (n : ℕ) :
    ((keyOrder key).order.sort (List.range n)).Pairwise (Before key) := by
  apply List.pairwise_of_forall_sublist
  intro i j hi
  have hh : key i ≤ key j :=
    of_decide_eq_true (((keyOrder key).sorted (List.range n)).forall_sublist hi)
  rcases hh.lt_or_eq with hh|hh
  · exact Or.inl hh
  · have hj : (keyOrder key).rel j i = true := decide_eq_true hh.ge
    have hu := (keyOrder key).reverse List.nodup_range hi hj
    exact Or.inr ⟨hh,List.pairwise_lt_range.forall_sublist hu⟩

theorem order_eq_merge (hb : ∀ i < n, key i ≤ U) :
    indices key n U.size = (List.range n).mergeSort (fun i j => decide (key i ≤ key j)) := by
  have hp := (VectorSort.perm key n U.size).trans ((keyOrder key).order.perm _).symm
  apply hp.eq_of_pairwise _ (VectorSort.stable hb) (order_sorted _ _)
  intro a b _ _ ha hb
  unfold Before at *
  omega

def item (xs : List ℕ) (i : ℕ) := xs[i]?.getD 0

theorem item_get (hi : i < xs.length) : item xs i = xs[i] := by
  simp [item,List.getElem?_eq_getElem hi]

theorem map_range (xs : List ℕ) : (List.range xs.length).map (item xs) = xs := by
  refine List.ext_getElem (by simp) ?_
  intro i hi hj
  rw [List.getElem_map,List.getElem_range,item_get hj]

theorem stable_reorder (hb : ∀ i < xs.length, key i ≤ U)
    (hr : ∀ i (hi : i < xs.length) j (hj : j < xs.length),
      decide (key i ≤ key j) = rel xs[i] xs[j]) :
    (indices key xs.length U.size).map (item xs) = xs.mergeSort rel := by
  rw [order_eq_merge hb]
  have hh := List.map_mergeSort (r:=fun i j => decide (key i ≤ key j))
    (s:=rel) (f:=item xs) (l:=List.range xs.length) (by
      intro i hi j hj
      rw [item_get (List.mem_range.mp hi),item_get (List.mem_range.mp hj)]
      exact hr i _ j _)
  rw [hh,map_range]

def sort (a k d : ℕ) (upper : E) (body : Cmd) :=
  order k (length a) upper body ▷
    tab d (length k) (put (entry a (entry k (reg 1))))

def sortCost (n U j : ℕ) := orderCost n U j + tabCost n 1

theorem sortCost_bound (n U j : ℕ) :
    sortCost n U j ≤ (j+48)*(n+1)*(U.size+1) := by
  have hh := VectorSort.cost_bound n U
  have he := Nat.le_mul_of_pos_right ((j+32)*(n+1)) (Nat.succ_pos U.size)
  unfold sortCost orderCost tabCost
  linarith

theorem sort_spec (h : Vector m a xs) (hv : ∀ i ∈ xs, i ≤ B)
    (step : ∀ i (hi : i < xs.length), ∀ t, ReadOnly m t → Term B I t (reg 1) i →
      Term B I t (entry a (reg 1)) xs[i] → Fills B I c t (key i) j)
    (upper : ∀ t, ReadOnly m t → Term B I t f U)
    (hu : U ≤ B) (hb : ∀ i < xs.length, key i ≤ U)
    (hr : ∀ i (hi : i < xs.length) j (hj : j < xs.length),
      decide (key i ≤ key j) = rel xs[i] xs[j])
    (hd : Slot d := by decide) (hk : Slot k := by decide) (hne : a ≠ k := by decide)
    (he : Fit (length a) := by decide) (hf : Fit f := by decide)
    (hl : Fit (length k) := by decide) (hg : Fit (entry a (entry k (reg 1))) := by decide) :
    Produces B I (sort a k d f c) m (sortCost xs.length U j)
      (fun i => dest k i ∨ dest d i) (fun u => Vector u d (xs.mergeSort rel)) := by
  let keys := (List.range xs.length).map key
  have hlen : keys.length = xs.length := by simp [keys]
  have hkey (i) (hi : i < keys.length) : keys[i] = key i := by
    simp [keys,List.getElem_map,List.getElem_range]
  have h₁ := order_spec (c:=c) (j:=j) (h.length.eq hlen.symm)
    (fun i hi t ht hi' _ => by
      rw [hkey i hi]
      exact step i (hi.trans_eq hlen) t ht (register hi')
        ((ht.vector h).entry (register hi') (hi.trans_eq hlen)))
    upper hu hkey (fun i hi => hb i (hi.trans_eq hlen)) hk he hf
  rw [hlen] at h₁
  apply h₁.seq
  intro t hh ht
  have hx := hh.vector h (show ¬dest k a from hne)
  rw [← stable_reorder hb hr]
  have h₂ := map_spec (I:=I) (B:=B) (j:=1) (f:=item xs) (c:=put (entry a (entry k (reg 1))))
    ht (fun i hi u hread _ he => by
      have hh := VectorSort.member.mp (List.getElem_mem hi)
      rw [item_get hh]
      exact fill ((hread.vector hx).entry he hh) (hv _ (List.getElem_mem hh)) hg) hd hl
  rw [VectorSort.length] at h₂
  exact h₂

end DSA.RAM.UnitHeap
