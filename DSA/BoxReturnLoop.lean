/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxReturnStep

@[expose] public section

namespace DSA.RAM.UnitHeap.Recovery
open Exact Exact.Term
open Exact.VectorSort (indices)
open scoped DSA.RAM.Block
variable {B a b n k j d i y x s W K : ℕ} {I : Words} {m t u : Mem}
   {xs ys zs is : List ℕ} {e : E} {S : ℕ → Prop} {X : Instance ℕ} {l r f : ℕ → ℕ}


def gather := loop (.lit 0) (reg 151) advance
def iterations (W n j : ℕ) := j*(perBand W n + 1)+1

theorem gather_spec (h : Params B W n b s X l r m)
    (hl : Labels n xs) (hx : Pair B 166 167 xs f m)
    (ho : Vector m 150 (sorted l xs W)) (hj : m 151 = j)
    (ha : Buffer B m 152 ys) (hw : xs.length ≤ W) (hk : j ≤ W)
    (hs : ys ++ pending X l r f b j xs = zs) (ht : zs.length = 5*xs.length) (I : Words) :
    Produces B I gather m (iterations W xs.length j) (zone 151 154)
      (fun u => Buffer B u 152 zs) := by
  induction j generalizing m ys with
  | zero =>
    have he : ys = zs := by
      change ys ++ [] = zs at hs
      simpa using hs
    rw [← he]
    exact Produces.stop (lit 0) (register hj) le_rfl (by unfold iterations;omega) ha
  | succ j ih =>
    have hy : ys.length ≤ 5*xs.length := by
      have hh := congrArg List.length hs
      rw [List.length_append,ht] at hh
      omega
    rw [next_band h.toInput hl,← List.append_assoc] at hs
    have hu := advance_spec h hl hx ho hj ha hw (by omega) hy I
    refine hu.cont (j:=iterations W xs.length j) (lit 0) (register hj)
      (by omega) (fun _ h => h) (by unfold iterations;rw [Nat.succ_mul];omega) ?_
    intro t gt ht'
    exact ih (h.next gt (by unfold zone;omega)) (gt.pair hx (by decide) (by decide))
      (gt.vector ho (by decide)) ht'.1 ht'.2 (by omega) hs

def setup := sortLabels ▷ set (.lit 151) (reg 168) ▷ blank 152 ▷ gather

theorem setup_spec (h : Params B W n b s X l r m)
    (hl : Labels n xs) (hw : xs.length ≤ W) (hf : ∀ i ∈ xs, f i < K)
    (hk : K ≤ W) (hx : Pair B 166 167 xs f m) (hK : m 168 = K) (I : Words) :
    Produces B I setup m (49*traffic W xs.length + 7 + iterations W xs.length K)
      (zone 150 154) (fun u => Buffer B u 152 (pending X l r f b K xs)) := by
  refine (sorted_spec h.toInput hl hx.labels.toVector I).step
    (by unfold dest zone;omega) (by omega) ?_
  intro t gt ht
  refine (scalar (d:=151) (register (gt.reg hK)) (hk.trans h.space)).step
    (by unfold dest zone;omega) (by omega) ?_
  intro u gu hu
  refine (empty_buffer B I u (d:=152)).step (by unfold dest zone;omega) (by omega) ?_
  intro v gv hv
  have hp := ((h.next gt (by unfold dest;omega)).next gu (by unfold dest;omega)).next gv
    (by unfold dest;omega)
  exact (gather_spec hp hl (gv.pair (gu.pair (gt.pair hx))) (gv.vector (gu.vector ht (by decide)) (by decide))
    (gv.reg hu) hv hw hk (List.nil_append _) (full_len X l r b hf) I).relax
    (by omega) (by unfold zone;omega)

end DSA.RAM.UnitHeap.Recovery
