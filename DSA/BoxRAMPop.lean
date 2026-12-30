/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMFrame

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

def popFrame := shelve ▷ restoreFrame ▷ fuse

theorem popFrame_spec (h : Pending B b s X T' k m)
    (hv : Result B a v m) (hf : Frozen B m t)
    (hw : Result B (a+v.1.ordinary.length) w t)
    (hl : ∀ i ∈ v.1.residual, f' i = v.2 i) (hr : ∀ i ∈ w.1.residual, f' i = w.2 i)
    (hk : amount v.1 + amount w.1 ≤ j) (I : Words) :
    Produces B I popFrame t (50*(j+1)) (zone 137 172)
      (fun u => Pending B b s X T' k u ∧ Result B a (v.1.join w.1,f') u ∧ u 137 = m 137) := by
  refine (shelve_spec hw I).step (by unfold zone;omega) (by omega) ?_
  intro m₁ g₁ y₁
  refine (restoreFrame_spec (hf.next g₁) I).step
    (by intro i hi;simp [stackSlots,slots] at hi;unfold zone;omega) (by omega) ?_
  intro m₂ g₂ y₂
  have he := g₂.reg (g₁.reg hw.index)
  refine (fuse_spec (y₂.stored hv) (g₂.stored y₁) he hl hr hk I).weaken
    (by omega) (by unfold zone;omega) ?_
  exact fun _ hh hz => ⟨hh.pending (y₂.pending h),hz,hh.reg (y₂.vars 137 (by decide))⟩

theorem Frozen.back (h : Frozen B m t) (hg : Grew S t u k) (he : u 137 = t 137) :
    Frozen B m u := by
  refine ⟨h.keep.trans hg.toKeep,⟨by decide,?_⟩,h.bounded⟩
  rw [he]
  exact hg.toKeep.slice h.header.view

theorem Frozen.pos (h : Frozen B m t) : 0 < t 137 := by have := h.header.view.lo;omega

def gapQuery := set (.lit 145) (reg 145 - E.lit 1) ▷ keep 140 146 (gapTest 145)

def Task.gap (T : Task) (X : Instance ℕ) (b s k : ℕ) :=
  let p := T.node X b s
  p.rest.filter (Box.Fast.bucket X p.marks k)

theorem Scope.gap_eq (ht : Scope W n b s M d a X T') (k : ℕ) :
    (T'.jobs.filter fun i => decide (Dispatch.pick X i 1 (T'.prior X b s) = 0 ∧
      Dispatch.count X i (T'.prior X b s) = k)) = T'.gap X b s k := by
  have he : (T'.jobs.filter fun i => decide (Dispatch.pick X i 1 (T'.prior X b s) = 0)) =
      (T'.node X b s).rest := Dispatch.rest_priority X ht.marks_fit T'.jobs
  unfold Task.gap
  dsimp only
  rw [← he,List.filter_filter]
  apply List.filter_congr
  intro i _
  have hh : Dispatch.count X i (T'.prior X b s) =
      (Box.key (T'.node X b s).marks (X.start i)).length :=
    Dispatch.count_priority X i ht.marks_fit
  simp [hh,Box.Fast.bucket,Bool.and_comm]

theorem gapQuery_spec (h : Params B W n b s X l r m)
    (ht : Scope W n b s M d a X T') (hp : Pending B b s X T' (k+1) m)
    (hk : k ≤ B) (I : Words) :
    Produces B I gapQuery m (10*(T'.jobs.length+1)) (fun i => dest 145 i ∨ dest 146 i)
      (fun t => Pending B b s X T' k t ∧ Vector t 146 (T'.gap X b s k)) := by
  have he := ((register (B:=B) (I:=I) hp.gaps).sub (lit 1) (by omega)).eq (Nat.add_sub_cancel _ _)
  refine (scalar (d:=145) he hk).step (by tauto) (by omega) ?_
  intro t gt y
  have hx := gt.vector hp.jobs (by decide)
  have hr := gt.vector hp.routes (by decide)
  have hh := gap_spec hx (h.small ht.labels) hr y I
  rw [ht.gap_eq] at hh
  refine hh.weaken (by unfold keepCost tabCost;omega) (by tauto) ?_
  exact fun _ hu hz => ⟨hu.pending ⟨hx,hr,gt.pair hp.inherited,y⟩,hz⟩

end DSA.RAM.UnitHeap
