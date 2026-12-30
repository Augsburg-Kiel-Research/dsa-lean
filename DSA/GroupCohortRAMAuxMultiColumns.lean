/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupCohortRAMAuxMultiCommit
public import DSA.GroupCohortRAMAuxMultiSetup

@[expose] public section

namespace DSA.RAM.UnitHeap.Multi
open Exact Exact.Term
open scoped DSA.RAM.Block
variable {B W n i j k d a x y w : ℕ} {D : Data B W} {P A : Pool W}
    {S T : ℕ → Prop} {m t u : Mem} {I : Words} {f g : ℕ → ℕ} {e : E}
    {c o z : Cmd} {xs ys : List ℕ}


def columnWork (i : ℕ) := scratch i ∨ (200 ≤ i ∧ i ≤ 214)
instance (i : ℕ) : Decidable (columnWork i) := by unfold columnWork;infer_instance

def runColumn (c o : Cmd) := reset ▷ bands c o ▷ closeColumn
def columns (c o : Cmd) := loop (reg 205) (E.lit 4 * reg 194) (runColumn c o)

theorem runColumn_spec (hc : UnitKernel c) (ho : HullKernel o) (b : Bounds D)
    (hk : 2*D.p ≤ k) (hu : k < 4*D.p) (h : Position D k m) (I : Words) :
    Produces B I (runColumn c o) m D.columnCost columnWork (Position D (k+1)) := by
  obtain ⟨A,h,hk',ha,hd⟩ := h
  have hp : 0 < k := by have := D.ppos;omega
  refine (reset_spec b h hk' hp I).step (by unfold SlotRange columnWork;omega)
    (by unfold Data.columnCost;omega) ?_
  intro t ht hs
  refine (bands_spec hc ho b hk hu le_rfl hs I).step
    (by unfold bandWork preparing columnWork scratch;omega) (by unfold Data.columnCost;omega) ?_
  intro u hg hm
  have hh := ht.trans hg
  have ha' := ha.keep hh (by unfold SlotRange bandWork preparing scratch;omega)
  exact (closeColumn_spec b hm ha' hd hk hu I).relax
    (by unfold Data.columnCost;omega) (by unfold SlotRange columnWork;omega)

theorem columns_aux (hc : UnitKernel c) (ho : HullKernel o) (b : Bounds D)
    (hk : 2*D.p ≤ k) (hu : k+i = 4*D.p) (h : Position D k m) (I : Words) :
    Produces B I (columns c o) m (i*(D.columnCost+1)+1) columnWork (Position D (4*D.p)) := by
  induction i generalizing k m with
  | zero =>
    have hh := h
    obtain ⟨_,h',hk',_⟩ := h
    have he := (lit (B:=B) (I:=I) 4).mul (register h'.param)
    exact Produces.stop (register hk') he (by omega) (by omega)
      (by rw [show 4*D.p = k by omega];exact hh)
  | succ i ih =>
    have hh := h
    obtain ⟨_,h',hk',_⟩ := h
    have he := (lit (B:=B) (I:=I) 4).mul (register h'.param)
    refine (runColumn_spec hc ho b hk (by omega) hh I).cont (j:=i*(D.columnCost+1)+1)
      (register hk') he (by omega) (fun _ hg => hg) (by rw [Nat.succ_mul];omega) ?_
    exact fun _ _ ht => ih (by omega) (by omega) ht

theorem columns_spec (hc : UnitKernel c) (ho : HullKernel o) (b : Bounds D)
    (h : Position D (2*D.p) m) (I : Words) :
    Produces B I (columns c o) m (2*D.p*(D.columnCost+1)+1) columnWork
      (Position D (4*D.p)) :=
  columns_aux hc ho b le_rfl (by omega) h I

theorem Pinned.keep (h : Pinned m t) (hg : Grew S t u w)
    (hs : ∀ i, 191 ≤ i → i ≤ 193 → ¬ S i) : Pinned m u :=
  ⟨hg.reg h.1 (hs _ (by decide) (by decide)),
    hg.reg h.2.1 (hs _ (by decide) (by decide)),
    hg.reg h.2.2 (hs _ (by decide) (by decide))⟩

def sweepInput := copyPtr 210 128 ▷ copyPtr 211 129 ▷ set (.lit 130) (length 128)

theorem sweepInput_spec (b : Bounds D) (h : Ready D m) (ha : Global D A m)
    (hd : Done D (4*D.p) A) (I : Words) :
    Produces B I sweepInput m 3 (SlotRange 128 130)
      (Input B W A.deck.size A.deck.X A.deck.l A.deck.r) := by
  have hn := hd.size.trans (D.past_le _)
  have hw : A.deck.size ≤ W := by have := b.count;omega
  refine (copyPtr_spec (d:=128) ha.left B I).step (by unfold SlotRange dest;omega)
    (by decide) ?_
  intro t ht hx
  refine (copyPtr_spec (d:=129) (ht.vector ha.right (by decide)) B I).step
    (by unfold SlotRange dest;omega) (by decide) ?_
  intro u hu hy
  refine (scalar (d:=130) (field_size (hu.vector hx (by decide))) (hn.trans b.nb)).weaken
    (by decide) (by unfold SlotRange dest;omega) ?_
  intro z hz hc
  exact ⟨⟨hz.vector (hu.vector hx (by decide)) (by decide),hz.vector hy (by decide),hc,
    hz.reg (hu.reg (ht.reg h.width))⟩,A.deck.ranked,hw,b.wb,A.deck.cap⟩

end DSA.RAM.UnitHeap.Multi
