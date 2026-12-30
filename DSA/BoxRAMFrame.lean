/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMStack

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

structure Restored (m t : Mem) : Prop extends Keep m t where
  vars : ∀ i, stackSlots i → t i = m i

theorem Restored.vector (h : Restored m t) (hx : Vector m d xs)
    (hd : stackSlots d := by decide) : Vector t d xs := by
  refine ⟨hx.slot,?_⟩
  rw [h.vars _ hd]
  exact h.toKeep.slice hx.view

theorem Restored.buffer (h : Restored m t) (hx : Buffer B m d xs)
    (hd : stackSlots d := by decide) : Buffer B t d xs := ⟨h.vector hx.toVector hd,hx.bound⟩

theorem Restored.pending (h : Restored m t) (hx : Pending B b s X T' k m) :
    Pending B b s X T' k t :=
  ⟨h.vector hx.jobs,h.vector hx.routes,⟨h.buffer hx.inherited.labels,h.buffer hx.inherited.colors⟩,
    (h.vars _ (by decide)).trans hx.gaps⟩

theorem Restored.stored (h : Restored m t) (hx : Result B a v m) :
    Stored B a 166 167 164 v t := by
  obtain ⟨ys,hy,hv,hw⟩ := hx.data
  exact ⟨ys,hy,⟨h.buffer hv.labels,h.buffer hv.colors⟩,h.buffer hw⟩

theorem Grew.pending (h : Grew S m t j) (hx : Pending B b s X T' k m)
    (h₁ : ¬ S 139 := by decide) (h₂ : ¬ S 140 := by decide) (h₃ : ¬ S 141 := by decide)
    (h₄ : ¬ S 144 := by decide) (h₅ : ¬ S 145 := by decide) :
    Pending B b s X T' k t :=
  ⟨h.vector hx.jobs h₂,h.vector hx.routes h₄,h.pair hx.inherited h₃ h₁,h.reg hx.gaps h₅⟩

theorem restoreFrame_spec (h : Frozen B m t) (I : Words) :
    Produces B I restoreFrame t 9 stackSlots (Restored m) := by
  have hh := restoreAt_spec (xs:=slots) (ys:=[]) (i:=0) h.bounded
    (fun _ h => h) (by decide) rfl h.header I
  exact hh.done (fun _ gt hu => ⟨h.keep.trans gt.toKeep,hu⟩)

theorem Vector.ptr (hx : Vector m d xs) (hs : Space B m j) : m d ≤ B := by
  have := hx.view.hi
  have := hs.room
  omega

theorem push_spec (h : Pending B b s X T' k m) (hr : Result B a v m)
    (hk : k ≤ B) (hp : m 137 ≤ B) (I : Words) :
    Produces B I saveFrame m 120 (dest 137) (Frozen B m) := by
  intro hs
  obtain ⟨ys,_,hv,hw⟩ := hr.data
  refine saveFrame_spec ?_ I hs
  intro j hj
  simp only [stackSlots,slots,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)|rfl
  · exact h.inherited.colors.ptr hs
  · exact h.jobs.ptr hs
  · exact h.inherited.labels.ptr hs
  · exact h.routes.ptr hs
  · exact h.gaps.le.trans hk
  · exact hw.ptr hs
  · exact hv.labels.ptr hs
  · exact hv.colors.ptr hs
  · exact hp

def shelve := copyPtr 166 170 ▷ copyPtr 167 171 ▷ copyPtr 164 172

theorem shelve_spec (h : Result B a v m) (I : Words) :
    Produces B I shelve m 3 (zone 170 172) (Stored B a 170 171 172 v) := by
  obtain ⟨ys,hy,hv,hw⟩ := h.data
  refine (hv.labels.copy (d:=170) I).step (by unfold zone dest;omega) (by decide) ?_
  intro t ht hv'
  refine ((ht.buffer hv.colors).copy (d:=171) I).step (by unfold zone dest;omega) (by decide) ?_
  intro u hu hq
  refine ((hu.buffer (ht.buffer hw)).copy (d:=172) I).weaken
    (by decide) (by unfold zone dest;omega) ?_
  exact fun _ hh hz => ⟨ys,hy,⟨hh.buffer (hu.buffer hv'),hh.buffer hq⟩,hz⟩

end DSA.RAM.UnitHeap
