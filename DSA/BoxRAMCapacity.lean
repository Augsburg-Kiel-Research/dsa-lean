/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMFinish

@[expose] public section

namespace DSA.RAM.UnitHeap
open Exact Exact.Term
open scoped DSA.RAM.Block
variable {B a b n k j d i y x s : ℕ} {I : Words} {m t u : Mem}
   {xs ys zs : List ℕ} {e f : E} {P Q : Mem → Prop} {S T : ℕ → Prop} {c g : Cmd}
variable {X : Instance ℕ} {l r : ℕ → ℕ} {W : ℕ}

open Box (budget levels)
open Box.Fast (capacity split Invariant SplitSpec)
open Box.Algorithm (Output)
variable {M d : ℕ} {u' v w : Output ℕ} {f' : ℕ → ℕ} {A : Finset ℕ}
variable {T' : Task}

open Box.Algorithm (Works empty sibling combineRows)
variable {F : Task}

open Box.Fast (width rowCount Located groups LocatedCorrect)


def budgetExpr : E := E.lit 2 * margin * (E.lit 8 + E.size margin * E.lit 2)
def rowExpr : E :=
  E.size (length 134) * ((E.lit 1 + E.lit 4 * reg 135) * reg 135) + E.lit 3 * reg 135
def capacityRows := set (.lit 135) budgetExpr ▷ set (.lit 168) rowExpr

theorem capacityRows_spec (h : Params B W n b s X l r m)
    (hx : Vector m 134 xs) (hh : rowCount b s xs.length ≤ W) (I : Words) :
    Produces B I capacityRows m 2 (fun i => dest 135 i ∨ dest 168 i)
      (fun t => t 168 = rowCount b s xs.length) := by
  have hp := Nat.mul_pos (Nat.mul_pos h.bp h.sp) h.sp
  have he : (b*s*s).size = (b*s*s).log2+1 := by
    exact le_antisymm (Nat.size_le.mpr Nat.lt_log2_self)
      (Nat.lt_size.mpr (Nat.log2_self_le hp.ne'))
  have hm := margin_spec (B:=B) (I:=I) h.rows h.strips
  have hb : Term B I m budgetExpr (budget (b*s*s)) :=
    ((lit 2).mul hm).mul ((lit 8).add ((hm.size.eq he).mul (lit 2)))
  have hv := hh.trans h.space
  have ht : budget (b*s*s) ≤ B := by unfold rowCount at hv;omega
  refine (scalar (d:=135) hb ht).seq (k:=1) (T:=dest 168) ?_
  intro t gt y
  have hr := register (B:=B) (I:=I) y
  have hu := ((lit 1).add ((lit 4).mul hr)).mul hr
  have hs := (gt.vector hx (by decide)).length (B:=B) (I:=I)
  exact scalar ((hs.size.mul hu).add ((lit 3).mul hr)) (hh.trans h.space)

theorem Params.recover (h : Params B W n b s X l r m) (hg : Grew auxWork m t k) :
    Params B W n b s X l r t :=
  h.next hg (by unfold auxWork;omega)

def fillUnit (c : Cmd) := capacityRows ▷ c ▷ finalizeUnit
def fillCost (W b s x : ℕ) := 2+auxRate W x (rowCount b s x)+50*(x+1)

theorem fillUnit_spec (hc : RecoveryKernel c) (h : Params B W n b s X l r m)
    (hx : Vector m 134 xs) (hl : Labels n xs) (hd : xs.Nodup)
    (hh : 10+10*xs.length+rowCount b s xs.length+b*s*s ≤ W)
    (hv : Solution b s X xs v) (hr : Result B 1 v m) (I : Words) :
    Produces B I (fillUnit c) m (fillCost W b s xs.length) (zone 135 190)
      (UnitAnswer b s X xs) := by
  let K := rowCount b s xs.length
  have hK : K ≤ W := by unfold K;omega
  have hB := h.space
  obtain ⟨ys,hy,hp,ho⟩ := hr.data
  have hz : ys.length ≤ xs.length := by
    have he := hv.correct.perm.length_eq
    rw [List.length_append] at he
    rw [hy.length_eq]
    omega
  have hy' : Labels n ys := fun i hi => hl _ (hv.correct.residual_mem (hy.mem_iff.mp hi))
  have hyd := hy.nodup_iff.mpr (List.nodup_append.mp (hv.correct.perm.nodup_iff.mpr hd)).1
  have ht : auxRate W ys.length K ≤ auxRate W xs.length K :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (traffic_le hz))
  have hs := placement hv hy h.bp
  unfold fillCost
  refine (capacityRows_spec h hx hK I).step (by unfold zone dest;omega) (by omega) ?_
  intro t gt ht'
  have h' := h.next gt (by unfold dest;omega)
  have he := hc h' hy' hyd (by omega) (hv.bound hy) hK (gt.pair hp) ht' I
  unfold K at ht
  refine he.step (by unfold auxWork zone;omega) (by omega) ?_
  intro u gu hu
  have hv' := gu.buffer (gt.buffer ho) (by unfold auxWork;omega)
  have hi := gu.reg (gt.reg hr.index) (by unfold auxWork;omega)
  have hw : u 160 = 1+(ordinary v.1.ordinary).length := by simp [ordinary,hi]
  exact (finalizeUnit_spec (h'.recover gu) hu.1 hu.2 hv'.toVector hw hl (by omega) hs.1 hs.2 I).relax
    (by omega) (by unfold zone;omega)

end DSA.RAM.UnitHeap
