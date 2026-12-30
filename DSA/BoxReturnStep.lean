/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxReturnLines

@[expose] public section

namespace DSA.RAM.UnitHeap.Recovery
open Exact Exact.Term
open Exact.VectorSort (indices)
open scoped DSA.RAM.Block
variable {B a b n k j d i y x s W K : ℕ} {I : Words} {m t u : Mem}
   {xs ys zs is : List ℕ} {e : E} {S : ℕ → Prop} {X : Instance ℕ} {l r f : ℕ → ℕ}


def advance := select ▷ make 154 band ▷ paste 152 154 152 ▷
  set (.lit 151) (reg 151 - E.lit 1)

def perBand (W n : ℕ) := 1000*traffic W n

theorem advance_spec (h : Params B W n b s X l r m)
    (hl : Labels n xs) (hx : Pair B 166 167 xs f m)
    (ho : Vector m 150 (sorted l xs W)) (hj : m 151 = j+1)
    (ha : Buffer B m 152 ys) (hw : xs.length ≤ W) (hk : j < W)
    (hs : ys.length ≤ 5*xs.length) (I : Words) :
    Produces B I advance m (perBand W xs.length) (zone 151 154)
      (fun u => u 151 = j ∧ Buffer B u 152
        (ys ++ records l r f xs (picks f b j xs (sorted l xs W)))) := by
  let is := picks f b j xs (sorted l xs W)
  let zs := records l r f xs is
  have hn : zs.length ≤ 5*xs.length := by
    unfold zs; rw [records_len]
    exact Nat.mul_le_mul_left _ (reduceLen ..)
  have hc : keepCost xs.length 1 + makeCost band zs.length +
      tabCost (ys.length+zs.length) 2 + 1 ≤ perBand W xs.length := by
    have hh : (band.part (reg 1)).cost = 5 := by decide
    unfold perBand keepCost makeCost
    rw [hh]
    have := traffic_len W xs.length
    unfold tabCost
    omega
  refine (select_spec h hx ho hj hw I).step (by unfold dest zone;omega) (by omega) ?_
  intro t gt ht
  have desc := band_spec (h.next gt (by unfold dest;omega)) hl (gt.pair hx) ht (picked l f b j W xs) I
  refine (make_spec (d:=154) (xs:=zs) desc).step (by unfold dest zone;omega) (by omega) ?_
  intro u gu hu
  have hz : Buffer B u 154 zs := ⟨hu,desc.bound⟩
  refine ((gu.buffer (gt.buffer ha)).paste (d:=152) hz I).step
    (by unfold dest zone;omega) (by omega) ?_
  intro v gv hv
  have hr := gv.reg (gu.reg (gt.reg hj))
  have hd := ((register (B:=B) (I:=I) hr).sub (lit 1) (by omega)).eq (Nat.add_sub_cancel ..)
  exact (scalar (d:=151) hd (hk.le.trans h.space)).weaken (by omega)
    (by unfold dest zone;omega) fun _ gg he => ⟨he,gg.buffer hv⟩

end DSA.RAM.UnitHeap.Recovery
