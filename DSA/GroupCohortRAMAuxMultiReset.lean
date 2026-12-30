/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupCohortRAMAuxMultiBand

@[expose] public section

namespace DSA.RAM.UnitHeap.Multi
open Exact Exact.Term
open scoped DSA.RAM.Block
variable {B W n i j k d a x y w : ℕ} {D : Data B W} {P A : Pool W}
    {S T : ℕ → Prop} {m t u : Mem} {I : Words} {f g : ℕ → ℕ} {e : E}
    {c o z : Cmd} {xs ys : List ℕ}


def reset := blank 200 ▷ blank 201 ▷ simple 202 (reg 193) ▷ simple 203 (.lit 0) ▷
  set (.lit 204) (.size (reg 222))

def globalInit := blank 210 ▷ blank 211 ▷ simple 212 (reg 193) ▷ simple 213 (.lit 0) ▷
  simple 214 (.lit 0) ▷ set (.lit 205) (E.lit 2 * reg 194)

theorem const_spec (hn : m 193 = n) (he : ∀ t, ReadOnly m t → Term B I t e x)
    (hx : x ≤ B) (hd : Slot d := by decide) (hf : Fit e := by decide) :
    Produces B I (simple d e) m (tabCost n 1) (dest d)
      (fun t => Vector t d (fields n (fun _ => x))) :=
  simple_spec hn (fun _ _ t ht _ => he t ht) (fun _ _ => hx) hd hf

theorem reset_spec (b : Bounds D) (h : Ready D m) (hk : m 205 = k) (hp : 0 < k)
    (I : Words) :
    Produces B I reset m D.fee (SlotRange 200 204) (Slide D k D.J) := by
  refine (blank_spec (d:=200) B I m).step (by unfold SlotRange dest;omega)
    (by unfold Data.fee;omega) ?_
  intro t ht hl
  refine (blank_spec (d:=201) B I t).step (by unfold SlotRange dest;omega)
    (by unfold Data.fee;omega) ?_
  intro u hu hr
  have hn := hu.reg (ht.reg h.count)
  refine (const_spec (d:=202) hn (fun _ h => register (h.reg hn)) b.nb).step
    (by unfold SlotRange dest;omega) (by unfold Data.fee tabCost;omega) ?_
  intro z hz hh
  refine (const_spec (d:=203) (hz.reg hn) (fun _ _ => lit 0) (Nat.zero_le B)).step
    (by unfold SlotRange dest;omega) (by unfold Data.fee tabCost;omega) ?_
  intro y hy ha
  have hg := ht.trans (hu.trans (hz.trans hy))
  refine (scalar (d:=204) (register (hg.reg h.scale)).size b.jb).weaken
    (by unfold Data.fee tabCost;omega) (by unfold SlotRange dest;omega) ?_
  intro w hw hj
  have h₀ := hg.trans hw
  have h₁ := hz.trans (hy.trans hw)
  have hc : Local D D.empty w :=
    ⟨(hu.trans h₁).vector hl (by decide),h₁.vector hr (by decide),
      (hy.trans hw).vector hh (by decide),hw.vector ha (by decide)⟩
  exact ⟨_,⟨h.keep h₀ (by unfold dest;omega),hc,hj,h₀.reg hk⟩,D.empty_column hp⟩

def Position (D : Data B W) (k : ℕ) (m : Mem) :=
  ∃ A, Ready D m ∧ m 205 = k ∧ Global D A m ∧ Done D k A

theorem init_spec (b : Bounds D) (h : Ready D m) (I : Words) :
    Produces B I globalInit m (D.fee / 2) (SlotRange 205 214) (Position D (2*D.p)) := by
  refine (blank_spec (d:=210) B I m).step (by unfold SlotRange dest;omega)
    (by unfold Data.fee;omega) ?_
  intro t ht hl
  refine (blank_spec (d:=211) B I t).step (by unfold SlotRange dest;omega)
    (by unfold Data.fee;omega) ?_
  intro u hu hr
  have hn := hu.reg (ht.reg h.count)
  refine (const_spec (d:=212) hn (fun _ h => register (h.reg hn)) b.nb).step
    (by unfold SlotRange dest;omega) (by unfold Data.fee tabCost;omega) ?_
  intro z hz hh
  refine (const_spec (d:=213) (hz.reg hn) (fun _ _ => lit 0) (Nat.zero_le B)).step
    (by unfold SlotRange dest;omega) (by unfold Data.fee tabCost;omega) ?_
  intro y hy ha
  refine (const_spec (d:=214) (hy.reg (hz.reg hn)) (fun _ _ => lit 0) (Nat.zero_le B)).step
    (by unfold SlotRange dest;omega) (by unfold Data.fee tabCost;omega) ?_
  intro w hw hd
  have hg := ht.trans (hu.trans (hz.trans (hy.trans hw)))
  refine (scalar (d:=205) ((lit 2).mul (register (hg.reg h.param))) (b.kb (by omega))).weaken
    (by unfold Data.fee tabCost;omega) (by unfold SlotRange dest;omega) ?_
  intro x hx hk
  have h₀ := hg.trans hx
  have h₁ := hz.trans (hy.trans (hw.trans hx))
  have hc : Global D D.empty x :=
    ⟨(hu.trans h₁).vector hl (by decide),h₁.vector hr (by decide),
      (hy.trans (hw.trans hx)).vector hh (by decide),(hw.trans hx).vector ha (by decide),
      hx.vector hd (by decide)⟩
  exact ⟨_,h.keep h₀ (by unfold dest;omega),hk,hc,D.empty_done⟩

end DSA.RAM.UnitHeap.Multi
