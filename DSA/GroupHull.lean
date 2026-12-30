/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupHullInterval

@[expose] public section

namespace DSA.RAM.UnitHeap.Multi.Hull
open Exact Exact.Term Box
open scoped DSA.RAM.Block
variable {B a b n k j d i y x W z N : ℕ} {I : Words} {m t u : Mem}
   {xs ys zs : List ℕ} {e f : E} {X : Instance ℕ} {l r : ℕ → ℕ}
   {ps : Fast.Located ℕ} {q : ℕ → ℕ}


def body := leftPass ▷ rightPass ▷ back 139 group ▷ back 140 row

theorem cost (hg : k ≤ n) (hj : j ≤ n) :
    fee k j + (fee k j + (fee n j + fee n j)) ≤ hullCost W n := by
  have hw : 1 ≤ (W.size+2)^4 := Nat.one_le_pow _ _ (by omega)
  exact le_trans (b:=2^30*1*(n+1)) (by unfold fee;omega)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hw))

theorem spec : HullKernel body := by
  intro B W n b X l r xs ps m hg I
  have h := catalog hg
  have hh := cost (W:=W) h.groups h.short
  intro hs
  have hs₀ := hs.weaken hh
  obtain ⟨v,hv,gv,L,hl,vl⟩ := left_spec h I (hs₀.weaken (Nat.le_add_right ..))
  have hs₁ := hs₀.next gv
  have h₁ := h.keep gv (by unfold dest;intros;omega)
  obtain ⟨w,hw,gw,R,hr,vr⟩ := right_spec h₁ I (hs₁.weaken (Nat.le_add_right ..))
  have hs₂ := hs₁.next gw
  have h₂ := h₁.keep gw (by unfold dest;intros;omega)
  obtain ⟨u,hu,gu,parent,hp,vp⟩ := parent_spec h₂ I (hs₂.weaken (Nat.le_add_right ..))
  have hs₃ := hs₂.next gu
  have h₃ := h₂.keep gu (by unfold dest;intros;omega)
  obtain ⟨t,ht,gt,offset,ho,vo⟩ := row_spec h₃ I hs₃
  have hc := hv.seq (hw.seq (hu.seq ht))
  have gw' := gw.trans (gu.trans gt)
  obtain ⟨Y,L',R',hy,hl',hr'⟩ := intervals h hl hr hp ho
  refine ⟨_,hc.weaken hh,(gv.trans gw').weaken hh ?_,Y,L',R',parent,offset,hy,
    hl'.symm ▸ gw'.vector vl (by unfold dest;omega),hr'.symm ▸
      (gu.trans gt).vector vr (by unfold dest;omega),gt.vector vp (by unfold dest;omega),vo⟩
  unfold hullWork dest
  intros
  omega

end DSA.RAM.UnitHeap.Multi.Hull
