/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxReturnRecords

@[expose] public section

namespace DSA.RAM.UnitHeap.Recovery
open Exact Exact.Term
open Exact.VectorSort (indices)
open scoped DSA.RAM.Block
variable {B a b n k j d i y x s W K : ℕ} {I : Words} {m t u : Mem}
   {xs ys zs is : List ℕ} {e : E} {S : ℕ → Prop} {X : Instance ℕ} {l r f : ℕ → ℕ}


def band : Recipe :=
  ⟨E.lit 5 * length 153,fun i =>
    let j := i % E.lit 5
    let k := i / E.lit 5
    let a := entry 153 k
    let x := entry 166 a
    .less j (.lit 1) (.less k (.lit 1) (.val (.lit 1)) (.val (.lit 0)))
      (.less j (.lit 2) (.val x) (.less j (.lit 3) (.val (entry 128 x))
        (.less j (.lit 4) (.val (entry 129 x)) (.val (entry 167 a)))))⟩

theorem band_spec (h : Params B W n b s X l r m) (hl : Labels n xs)
    (hx : Pair B 166 167 xs f m) (hv : Vector m 153 is) (hi : Labels xs.length is)
    (I : Words) : Describes B I m band (records l r f xs is) := by
  refine ⟨?_,?_,?_⟩
  · intro j hj
    obtain ⟨i,hi',rfl⟩ := List.getElem_of_mem hj
    have hh : i/5 < is.length := by rw [records_len] at hi';omega
    have ha := hi _ (List.getElem_mem hh)
    have hm := List.getElem_mem ha
    have hw := h.cap _ (hl _ hm)
    have hf := hx.colors.bound _ (List.mem_map_of_mem (f:=f) hm)
    have hu := hx.labels.bound _ hm
    have := h.size
    have := h.space
    rw [records_at hi' hh,item_get ha]
    split_ifs <;> omega
  · intro t ht
    rw [records_len]
    exact (lit 5).mul (ht.vector hv).length
  · intro i hi' t ht e he
    have hh : i/5 < is.length := by rw [records_len] at hi';omega
    have ha := hi _ (List.getElem_mem hh)
    have hk := he.div (lit 5) (by decide)
    have hj := he.mod (lit 5) (by decide)
    have hz := (ht.vector hv).entry hk hh
    have hc := color (ht.vector hx.colors.toVector) hz ha
    have hu := (ht.vector hx.labels.toVector).entry hz ha
    have hm := hl _ (List.getElem_mem ha)
    rw [records_at hi' hh]
    split
    · refine .yes hj (lit 1) (by omega) ?_
      split
      · exact .yes hk (lit 1) (by omega) (.val (lit 1))
      · exact .no hk (lit 1) (by omega) (.val (lit 0))
    · refine .no hj (lit 1) (by omega) ?_
      split
      · rw [item_get ha]
        exact .yes hj (lit 2) (by omega) (.val hu)
      · refine .no hj (lit 2) (by omega) ?_
        split
        · rw [item_get ha]
          exact .yes hj (lit 3) (by omega) (.val ((ht.vector h.left).field hu hm))
        · refine .no hj (lit 3) (by omega) ?_
          split
          · rw [item_get ha]
            exact .yes hj (lit 4) (by omega) (.val ((ht.vector h.right).field hu hm))
          · exact .no hj (lit 4) (by omega) (.val hc)

end DSA.RAM.UnitHeap.Recovery
