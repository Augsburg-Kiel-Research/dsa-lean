/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupCohortRAMAuxMultiColumns

@[expose] public section

namespace DSA.RAM.UnitHeap.Multi
open Exact Exact.Term
open scoped DSA.RAM.Block
variable {B W n i j k d a x y w : ℕ} {D : Data B W} {P A : Pool W}
    {S T : ℕ → Prop} {m t u : Mem} {I : Words} {f g : ℕ → ℕ} {e : E}
    {c o z : Cmd} {xs ys : List ℕ}


def restore := copyPtr 191 128 ▷ copyPtr 192 129 ▷ copyPtr 193 130

def Restored (m t : Mem) := t 128 = m 128 ∧ t 129 = m 129 ∧ t 130 = m 130

theorem restore_spec (b : Bounds D) (h : Ready D t) (hp : Pinned m t) (I : Words) :
    Produces B I restore t 3 (SlotRange 128 130) (Restored m) := by
  refine (alias_spec (d:=128) h.left B I).step (by unfold SlotRange dest;omega)
    (by decide) ?_
  intro u hu hx
  refine (alias_spec (d:=129) (hu.vector h.right (by decide)) B I).step
    (by unfold SlotRange dest;omega) (by decide) ?_
  intro v hv hy
  refine (scalar (d:=130) (register (hv.reg (hu.reg h.count))) b.nb).weaken
    (by decide) (by unfold SlotRange dest;omega) ?_
  intro w hw hn
  exact ⟨(hv.trans hw).reg (hx.1.trans hp.1),
    hw.reg (hy.1.trans (hu.reg hp.2.1)),(hn.trans h.count.symm).trans hp.2.2⟩

theorem preserve_answer {τ : ℚ} {X : Instance ℕ} (h : Answer n τ X t)
    (hg : Grew S t u w) (hs : ¬ S 224 := by decide) : Answer n τ X u := by
  obtain ⟨xs,num,den,y,hp,hx,hy,hd⟩ := h
  exact ⟨xs,num,den,y,hp,hg.vector hx hs,hy,hd⟩

def finishWork (i : ℕ) := (128 ≤ i ∧ i ≤ 130) ∨ i = 132 ∨ i = 224
def output (z : Cmd) := sweepInput ▷ sweep ▷ z ▷ restore

theorem output_spec (he : Export z) (b : Bounds D) (h : Position D (4*D.p) t)
    (hp : Pinned m t) (I : Words) :
    Produces B I (output z) t (D.fee + sweepCost W D.n + D.fee) finishWork
      (fun u => Answer D.n D.τ D.X u ∧ Restored m u) := by
  obtain ⟨A,h,_,ha,hd⟩ := h
  have hn := hd.size.trans (D.past_le _)
  have hc : sweepCost W A.deck.size ≤ sweepCost W D.n :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right hn 1))
  refine (sweepInput_spec b h ha hd I).step (by unfold finishWork SlotRange;omega)
    (by unfold Data.fee;omega) ?_
  intro u hu hv
  refine (sweep_spec hv b.space I).step (by unfold finishWork;omega)
    (by unfold Data.fee;omega) ?_
  intro v hg hy
  obtain ⟨row,hr,hx⟩ := hy
  have h₀ := hu.trans hg
  have h₁ := h.keep h₀ (by unfold SlotRange;omega)
  have ha' := ha.keep h₀ (by unfold SlotRange;omega)
  refine (he b h₁ ha' hd hr hx I).step (by unfold finishWork dest;omega)
    (by unfold Data.fee;omega) ?_
  intro y ht ho
  have h₂ := h₁.keep ht (by unfold dest;omega)
  have hp' := hp.keep (h₀.trans ht) (by unfold SlotRange dest;omega)
  refine (restore_spec b h₂ hp' I).weaken (by unfold Data.fee;omega)
    (by unfold finishWork SlotRange;omega) ?_
  exact fun _ hh hf => ⟨preserve_answer ho hh,hf⟩

def controller (c o z : Cmd) := setup ▷ globalInit ▷ columns c o ▷ output z

def changed (i : ℕ) := (128 ≤ i ∧ i ≤ 130) ∨ work i

theorem controller_aux (hc : UnitKernel c) (ho : HullKernel o) (he : Export z)
    (b : Bounds D) (h : Source D m) (I : Words) :
    Produces B I (controller c o z) m D.allCost changed
      (fun u => Answer D.n D.τ D.X u ∧ Restored m u) := by
  refine (setup_spec b h I).step (by unfold changed work SlotRange;omega)
    (by unfold Data.allCost;omega) ?_
  intro t ht hs
  refine (init_spec b hs.1 I).step (by unfold changed work SlotRange;omega)
    (by unfold Data.allCost;omega) ?_
  intro u hu hi
  refine (columns_spec hc ho b hi I).step (by unfold changed work columnWork scratch;omega)
    (by unfold Data.allCost;omega) ?_
  intro v hv hp
  have hf := hs.2.keep (hu.trans hv) (by unfold SlotRange columnWork scratch;omega)
  exact (output_spec he b hp hf I).relax
    (by unfold Data.allCost;omega) (by unfold changed work finishWork;omega)

theorem restore_work (hg : Grew changed m t w) (hr : Restored m t) : Grew work m t w := by
  refine ⟨hg.toKeep,?_,hg.hi,hg.boundary,hg.free⟩
  intro i hi hj
  by_cases hh : 128 ≤ i ∧ i ≤ 130
  · have : i = 128 ∨ i = 129 ∨ i = 130 := by omega
    rcases this with rfl|rfl|rfl
    · exact hr.1
    · exact hr.2.1
    · exact hr.2.2
  exact hg.vars _ hi (fun hs => hs.elim hh hj)

end DSA.RAM.UnitHeap.Multi
