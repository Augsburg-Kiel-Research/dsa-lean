/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMPop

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

/-- The gap cursor and the parent pointer are both zero precisely
when the depth-first walk has completed its root. -/
def enter := saveFrame ▷ copyPtr 146 140 ▷ openNode
def noop := set (.lit 145) (reg 145)
def advance := gapQuery ▷ branch .less (.lit 0) (length 146) enter noop
def traverse := branch .less (.lit 0) (reg 145) advance popFrame
def walk := loop (.lit 0) (reg 137 + reg 145) traverse

def Drive (B : ℕ) (I : Words) (m : Mem) (k : ℕ) (P : Mem → Prop) :=
  Space B m k → ∃ t, Grew (zone 137 172) m t k ∧ P t ∧
    ∀ u j, Runs B I walk t u j → Runs B I walk m u (k+j)

theorem Drive.stay (h : P m) : Drive B I m k P :=
  fun _ => ⟨m,Grew.refl _ _ _,h,fun _ _ h => h.weaken (by omega)⟩

theorem Drive.change (h : Drive B I m n P) (hk : n ≤ k)
    (hp : ∀ t, Grew (zone 137 172) m t n → P t → Q t) : Drive B I m k Q := by
  intro hs
  obtain ⟨t,hg,ht,hu⟩ := h (hs.weaken hk)
  exact ⟨t,hg.weaken hk (fun _ h => h),hp _ hg ht,fun _ _ h => (hu _ _ h).weaken (by omega)⟩

theorem Drive.thenDo (h : Drive B I m n P) (hcost : n+j ≤ k)
    (h' : ∀ t, Grew (zone 137 172) m t n → P t → Drive B I t j Q) :
    Drive B I m k Q := by
  intro hs
  obtain ⟨t,hg,ht,hu⟩ := h (hs.weaken (by omega))
  obtain ⟨u,hg',ht',hu'⟩ := h' _ hg ht ((hs.weaken hcost).next hg)
  exact ⟨_,(hg.trans hg').weaken hcost (fun _ hi => hi.elim id id),ht',
    fun _ _ h => (hu _ _ (hu' _ _ h)).weaken (by omega)⟩

theorem Drive.step (h : Produces B I traverse m n S P) (he : 0 < m 137 + m 145)
    (hk : n+1 ≤ k) (hz : ∀ i, S i → zone 137 172 i) : Drive B I m k P := by
  intro hs
  obtain ⟨t,ht,hg,hu⟩ := h (hs.weaken (by omega))
  refine ⟨_,hg.weaken (by omega) hz,hu,?_⟩
  intro u j hj
  have ha := lit (B:=B) (I:=I) (m:=m) 0
  have hb := (register (B:=B) (I:=I) (rfl : m 137 = m 137)).add (register (rfl : m 145 = m 145))
  exact (Runs.cont ha.1 hb.1 he (by decide) (by decide) ht hj).weaken (by omega)

theorem Drive.finish (h : Drive B I m n P)
    (hd : ∀ t, P t → t 137 + t 145 = 0) :
    Produces B I walk m (n+1) (zone 137 172) P := by
  intro hs
  obtain ⟨t,hg,ht,hu⟩ := h (hs.weaken (by omega))
  have ha := lit (B:=B) (I:=I) (m:=t) 0
  have hb := (register (B:=B) (I:=I) (rfl : t 137 = t 137)).add (register (rfl : t 145 = t 145))
  exact ⟨_,hu _ _ (Runs.finish traverse ha.1 hb.1 (hd _ ht).le (by decide) (by decide)),
    hg.weaken (by omega) (fun _ h => h),ht⟩

theorem drive_return (h : Pending B b s X T' k m)
    (hv : Result B a v m) (hf : Frozen B m t)
    (hw : Result B (a+v.1.ordinary.length) w t) (hd : t 145 = 0)
    (hl : ∀ i ∈ v.1.residual, f' i = v.2 i) (hr : ∀ i ∈ w.1.residual, f' i = w.2 i)
    (hk : amount v.1 + amount w.1 ≤ j) (I : Words) :
    Drive B I t (60*(j+1))
      (fun u => Pending B b s X T' k u ∧ Result B a (v.1.join w.1,f') u ∧ u 137 = m 137) := by
  have hp := popFrame_spec h hv hf hw hl hr hk I
  refine Drive.step (n:=1+50*(j+1)) (S:=zone 137 172) ?_
    (by have := hf.pos;omega) (by omega) (fun _ h => h)
  exact Produces.branch ((lit 0).lt (register hd)) (by omega) (fun _ => hp)

end DSA.RAM.UnitHeap
